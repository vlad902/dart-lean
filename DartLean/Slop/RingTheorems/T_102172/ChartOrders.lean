module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.RingTheory.Etale.Descent
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.TensorProduct.Quotient
public import TauCeti.RingTheory.Etale.AdjoinRoot
public import TauCeti.RingTheory.Etale.Discriminant
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import TauCeti.RingTheory.DiscreteValuationRing.Eisenstein
public import TauCeti.RingTheory.DiscreteValuationRing.Etale
public import TauCeti.RingTheory.Etale.Normal
public import Mathlib.Algebra.Ring.GeomSum
public import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
public import TauCeti.RingTheory.AdjoinRoot.Basic
public import TauCeti.RingTheory.Ideal.GoingUp
public import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.LocalProperties.Basic

@[expose] public section

/-! # Polynomial charts and discrete valuation orders -/

section

/-! ## The finite-coordinate chart of the quadratic section

The norm gives a monic equation for the polynomial coordinate when its leading coefficient is
invertible. After the section loses its quadratic coordinate, the chart is a tower of root
algebras, and the two equations give explicit tests for étaleness.
-/

namespace DartLean.J2JapaneseSection

open Polynomial
open scoped TensorProduct

variable {A : Type*} [CommRing A]

/-- The finite-coordinate quadratic algebra, with equation `z² + ε z = c`. -/
abbrev PolynomialChart (ε : A) (c : A[X]) := QuadraticAlgebra A[X] c (-C ε)

/-- The finite-coordinate chart cut out by `f + gz`. -/
abbrev PolynomialSection (ε : A) (c f g : A[X]) :=
  PolynomialChart ε c ⧸ Ideal.span {(⟨f, g⟩ : PolynomialChart ε c)}

/-- The norm of the equation of the section in the polynomial chart. -/
noncomputable def sectionNorm (ε : A) (c f g : A[X]) : A[X] :=
  QuadraticAlgebra.norm (⟨f, g⟩ : PolynomialChart ε c)

theorem sectionNorm_eq (ε : A) (c f g : A[X]) :
    sectionNorm ε c f g = f ^ 2 - C ε * f * g - c * g ^ 2 := by
  simp only [sectionNorm, QuadraticAlgebra.norm_def]
  ring

theorem algebraMap_sectionNorm (ε : A) (c f g : A[X]) :
    algebraMap A[X] (PolynomialSection ε c f g) (sectionNorm ε c f g) = 0 := by
  let s : PolynomialChart ε c := ⟨f, g⟩
  let I := Ideal.span {s}
  change Ideal.Quotient.mk I (algebraMap A[X] (PolynomialChart ε c)
    (QuadraticAlgebra.norm s)) = 0
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star, map_mul]
  have hs : Ideal.Quotient.mk I s = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton s))
  rw [hs, zero_mul]

/-- A unit leading coefficient of the norm makes the section module finite over the base. -/
theorem finite_polynomialSection (ε : A) (c f g : A[X])
    (h : IsUnit (sectionNorm ε c f g).leadingCoeff) :
    Module.Finite A (PolynomialSection ε c f g) := by
  let S := PolynomialSection ε c f g
  let p := sectionNorm ε c f g
  obtain ⟨u, hu⟩ := h
  let q := p * C (↑u⁻¹ : A)
  have hq : q.Monic := by
    change (p * C (↑u⁻¹ : A)).leadingCoeff = 1
    rw [leadingCoeff_mul_C_of_isUnit (Units.isUnit u⁻¹), ← hu, Units.mul_inv]
  have hq0 : algebraMap A[X] S q = 0 := by
    rw [show q = p * C (↑u⁻¹ : A) by rfl, map_mul, algebraMap_sectionNorm, zero_mul]
  let B := A[X] ⧸ Ideal.span {q}
  let φ : B →ₐ[A] S :=
    Ideal.Quotient.liftₐ (Ideal.span {q}) (Algebra.algHom A A[X] S) <| by
      intro r hr
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hr
      change algebraMap A[X] S (q * t) = 0
      rw [map_mul, hq0, zero_mul]
  let z : S := Ideal.Quotient.mk _ QuadraticAlgebra.omega
  let ψ : B × B →ₗ[A] S :=
    φ.toLinearMap.coprod ((LinearMap.mulLeft A z).comp φ.toLinearMap)
  have : Module.Finite A B := hq.finite_quotient
  apply Module.Finite.of_surjective ψ
  intro t
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective t
  refine ⟨(Ideal.Quotient.mk _ y.re, Ideal.Quotient.mk _ y.im), ?_⟩
  change algebraMap A[X] S y.re + z * algebraMap A[X] S y.im = Ideal.Quotient.mk _ y
  change Ideal.Quotient.mk _ (algebraMap A[X] (PolynomialChart ε c) y.re) +
    Ideal.Quotient.mk _ QuadraticAlgebra.omega *
      Ideal.Quotient.mk _ (algebraMap A[X] (PolynomialChart ε c) y.im) =
    Ideal.Quotient.mk _ y
  rw [← map_mul, ← map_add]
  congr 1
  ext <;> simp

/-- Under the chart's degree bounds only `f²` contributes the leading term of the norm. -/
theorem sectionNorm_leadingCoeff [Nontrivial A] (ε : A) {c f g : A[X]} {n : ℕ}
    (hn : 2 ≤ n) (hf : f.natDegree = n) (hg : g.natDegree ≤ n - 2)
    (hc : c.natDegree ≤ 3) (hu : IsUnit f.leadingCoeff) :
    (sectionNorm ε c f g).leadingCoeff = f.leadingCoeff ^ 2 := by
  have hsq : f.leadingCoeff * f.leadingCoeff ≠ 0 := (hu.mul hu).ne_zero
  have hfd : (f ^ 2).natDegree = n + n := by
    rw [pow_two, natDegree_mul' hsq, hf]
  have h₁ : (C ε * f * g).natDegree ≤ n + (n - 2) :=
    natDegree_mul_le.trans (Nat.add_le_add (by simpa [hf] using natDegree_C_mul_le ε f) hg)
  have h₂ : (c * g ^ 2).natDegree ≤ 3 + ((n - 2) + (n - 2)) := by
    rw [pow_two]
    exact natDegree_mul_le.trans
      (Nat.add_le_add hc (natDegree_mul_le.trans (Nat.add_le_add hg hg)))
  have h₁' : (C ε * f * g).natDegree < (f ^ 2).natDegree := by rw [hfd]; omega
  have h₂' : (c * g ^ 2).natDegree < (f ^ 2 - C ε * f * g).natDegree := by
    rw [natDegree_sub_eq_left_of_natDegree_lt h₁', hfd]
    omega
  rw [sectionNorm_eq, leadingCoeff_sub_of_degree_lt (degree_lt_degree h₂'),
    leadingCoeff_sub_of_degree_lt (degree_lt_degree h₁'), pow_two, leadingCoeff_mul' hsq, pow_two]

/-- A section with unit leading coefficient is finite in the polynomial chart. -/
theorem finite_polynomialSection_of_degree [Nontrivial A] (ε : A) {c f g : A[X]} {n : ℕ}
    (hn : 2 ≤ n) (hf : f.natDegree = n) (hg : g.natDegree ≤ n - 2)
    (hc : c.natDegree ≤ 3) (hu : IsUnit f.leadingCoeff) :
    Module.Finite A (PolynomialSection ε c f g) :=
  finite_polynomialSection ε c f g <| by
    rw [sectionNorm_leadingCoeff ε hn hf hg hc hu]
    exact hu.pow 2

/-- A finite free algebra over a local ring is étale if its closed fibre is étale. -/
theorem etale_of_finite_free_residue (B : Type*) [CommRing B] [Algebra A B]
    [IsLocalRing A] [Module.Finite A B] [Module.Free A B]
    (h : Algebra.Etale (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField A ⊗[A] B)) :
    Algebra.Etale A B := by
  classical
  let b := Module.Free.chooseBasis A B
  apply TauCeti.Algebra.etale_of_isUnit_discr b
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  exact (TauCeti.Algebra.algebraMap_discr_ne_zero_iff_etale_baseChange b _).mpr h

section Quadratic

variable (a b : A)

private noncomputable def quadraticPolynomial : A[X] := X ^ 2 - C b * X - C a

private theorem quadraticPolynomial_monic : (quadraticPolynomial a b).Monic := by
  nontriviality A
  simpa [quadraticPolynomial, sub_eq_add_neg, neg_mul] using (isMonicOfDegree_add_add_two (-b) (-a)).monic

/-- A quadratic algebra is the extension by the root of its monic equation. -/
noncomputable def quadraticAdjoinRootEquiv :
    AdjoinRoot (X ^ 2 - C b * X - C a : A[X]) ≃ₐ[A] QuadraticAlgebra A a b := by
  let p : A[X] := X ^ 2 - C b * X - C a
  let x := AdjoinRoot.root p
  let z : QuadraticAlgebra A a b := QuadraticAlgebra.omega
  have hxz : p.eval₂ (algebraMap A (QuadraticAlgebra A a b)) z = 0 := by
    simp [p, z, pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  have hx : x * x = a • (1 : AdjoinRoot p) + b • x := by
    have H := AdjoinRoot.eval₂_root p
    simp only [p, eval₂_sub, eval₂_X, eval₂_mul, eval₂_C,
      pow_two] at H
    change x * x - (algebraMap A (AdjoinRoot p) b) * x -
      algebraMap A (AdjoinRoot p) a = 0 at H
    rw [Algebra.smul_def, Algebra.smul_def, mul_one]
    linear_combination H
  let F : AdjoinRoot p →ₐ[A] QuadraticAlgebra A a b :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId A _) z hxz
  let G : QuadraticAlgebra A a b →ₐ[A] AdjoinRoot p := QuadraticAlgebra.lift ⟨x, hx⟩
  have he : F x = z := AdjoinRoot.liftAlgHom_root _ _ _ _
  have he' : G z = x := by simp [G, z]
  apply AlgEquiv.ofAlgHom F G
  · apply QuadraticAlgebra.algHom_ext
    change F (G z) = z
    rw [he', he]
  · apply AdjoinRoot.algHom_ext
    change G (F x) = x
    rw [he, he']

/-- The discriminant criterion for the second root algebra in the tower. -/
theorem etale_quadratic_of_isUnit (h : IsUnit (b ^ 2 + 4 * a)) :
    Algebra.Etale A (QuadraticAlgebra A a b) := by
  let p := quadraticPolynomial a b
  let e : AdjoinRoot p ≃ₐ[A] QuadraticAlgebra A a b := quadraticAdjoinRootEquiv a b
  let z : QuadraticAlgebra A a b := QuadraticAlgebra.omega
  have hsq : (2 * z - algebraMap A _ b) ^ 2 =
      algebraMap A (QuadraticAlgebra A a b) (b ^ 2 + 4 * a) := by
    rw [← QuadraticAlgebra.discr_def, QuadraticAlgebra.algebraMap_discr]
    congr 1
    rw [two_mul]
    ext <;> simp [z]
  have hd : IsUnit (2 * z - algebraMap A _ b) :=
    (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (hsq.symm ▸ h.map (algebraMap A _))
  have he : e (AdjoinRoot.root p) = z := by
    change (X : A[X]).eval₂ (algebraMap A (QuadraticAlgebra A a b)) z = z
    exact eval₂_X _ _
  have hder : e (AdjoinRoot.mk p p.derivative) = 2 * z - algebraMap A _ b := by
    have hp : p.derivative = C 2 * X - C b := by simp [p, quadraticPolynomial, derivative_pow]
    rw [hp, map_sub, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C]
    change e (algebraMap A _ 2 * AdjoinRoot.root p - algebraMap A _ b) = _
    rw [map_sub, map_mul, e.commutes, he, e.commutes, map_ofNat]
  have : Algebra.Etale A (AdjoinRoot p) := (quadraticPolynomial_monic a b).etale_adjoinRoot_iff.mpr
    (separable_iff_isUnit_mk_derivative.mpr ((MulEquiv.isUnit_map (f := e.toRingEquiv.toMulEquiv)).mp (hder.symm ▸ hd)))
  exact Algebra.Etale.of_equiv e

end Quadratic

/-- With a scalar section equation, reduction acts on both quadratic coordinates. -/
noncomputable def polynomialSectionEquiv (ε : A) (c f : A[X]) :
    PolynomialSection ε c f 0 ≃ₐ[A]
      QuadraticAlgebra (AdjoinRoot f) (AdjoinRoot.mk f c) (AdjoinRoot.mk f (-C ε)) := by
  let φ : PolynomialChart ε c →ₐ[A]
      QuadraticAlgebra (AdjoinRoot f) (AdjoinRoot.mk f c) (AdjoinRoot.mk f (-C ε)) :=
    { QuadraticAlgebra.mapRingHom (AdjoinRoot.mk f) c (-C ε) with
      commutes' := fun _ => rfl }
  have hsurj : Function.Surjective φ :=
    QuadraticAlgebra.mapRingHom_surjective _ _ _ (Ideal.Quotient.mk_surjective)
  have hk : Ideal.span {(⟨f, 0⟩ : PolynomialChart ε c)} = RingHom.ker φ.toRingHom := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change (⟨f, 0⟩ : PolynomialChart ε c) ∣ x ↔ _ = 0
    rw [QuadraticAlgebra.ext_iff]
    change _ ↔ AdjoinRoot.mk f x.re = 0 ∧ AdjoinRoot.mk f x.im = 0
    rw [AdjoinRoot.mk_eq_zero, AdjoinRoot.mk_eq_zero]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨y.re, by simp⟩, ⟨y.im, by simp⟩⟩
    · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
      exact ⟨⟨r, s⟩, by ext <;> simp [hr, hs]⟩
  exact (Ideal.quotientEquivAlgOfEq A hk).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)

section BaseChange

variable (B : Type*) [CommRing B] [Algebra A B]

noncomputable def polynomialQuadraticMap (c d : A[X]) :
    QuadraticAlgebra A[X] c d →ₐ[A]
      QuadraticAlgebra B[X] (c.map (algebraMap A B)) (d.map (algebraMap A B)) :=
  { QuadraticAlgebra.mapRingHom (mapRingHom (algebraMap A B)) c d with
    commutes' := fun a => by
      apply QuadraticAlgebra.ext
      · exact map_C _
      · change (0 : A[X]).map (algebraMap A B) = 0
        exact (mapRingHom (algebraMap A B)).map_zero }

noncomputable def polynomialQuadraticBaseChange (c d : A[X]) :
    B ⊗[A] QuadraticAlgebra A[X] c d ≃ₐ[B]
      QuadraticAlgebra B[X] (c.map (algebraMap A B)) (d.map (algebraMap A B)) := by
  let Q := QuadraticAlgebra A[X] c d
  let c' := c.map (algebraMap A B)
  let d' := d.map (algebraMap A B)
  let Q' := QuadraticAlgebra B[X] c' d'
  let T := B ⊗[A] Q
  let I : Q →ₐ[A] T := Algebra.TensorProduct.includeRight
  let F : T →ₐ[B] Q' := (polynomialQuadraticMap B c d).liftEquiv A B Q Q'
  let x := I (algebraMap A[X] Q X)
  let z := I QuadraticAlgebra.omega
  let τ : B[X] →ₐ[B] T := aeval x
  have hτ (p : A[X]) : τ (p.map (algebraMap A B)) = I (algebraMap A[X] Q p) := by
    have H := map_aeval_eq_aeval_map (φ := algebraMap A B) (ψ := I.toRingHom)
      (by ext a; exact (I.commutes a).symm) p (algebraMap A[X] Q X)
    have H₀ : aeval (algebraMap A[X] Q X) p = algebraMap A[X] Q p := by
      change aeval ((Algebra.algHom A A[X] Q) X) p = (Algebra.algHom A A[X] Q) p
      simpa only [aeval_X_left_apply] using
        (aeval_algHom_apply (Algebra.algHom A A[X] Q) X p)
    rw [H₀] at H
    exact H.symm
  have hz : z * z = τ c' + τ d' * z := by
    rw [show τ c' = I (algebraMap A[X] Q c) from hτ c,
      show τ d' = I (algebraMap A[X] Q d) from hτ d]
    simp only [z, ← map_mul, ← map_add]
    congr 1
    exact QuadraticAlgebra.omega_mul_omega_eq_algebraMap
  let : Algebra B[X] T := τ.toRingHom.toAlgebra
  let G₀ : Q' →ₐ[B[X]] T := QuadraticAlgebra.lift ⟨z, by
    change z * z = τ c' * 1 + τ d' * z
    rwa [mul_one]⟩
  let G : Q' →ₐ[B] T :=
    { G₀.toRingHom with
      commutes' := fun b => by
        change G₀ (algebraMap B[X] Q' (C b)) = algebraMap B T b
        rw [G₀.commutes]
        exact aeval_C x b }
  have hG (q : Q') : G q = τ q.re + τ q.im * z := by
    change τ q.re * 1 + τ q.im * z = _
    rw [mul_one]
  have hF (q : Q) : F (I q) = polynomialQuadraticMap B c d q := by
    change (1 : B) • polynomialQuadraticMap B c d q = _
    simp
  have hFτ (p : B[X]) : F (τ p) = algebraMap B[X] Q' p := by
    have H : F.comp τ = Algebra.algHom B B[X] Q' := by
      apply Polynomial.algHom_ext
      rw [AlgHom.comp_apply, show τ X = x from aeval_X x]
      change F (I (algebraMap A[X] Q X)) = _
      rw [hF]
      exact QuadraticAlgebra.ext (map_X _) (map_zero _)
    exact DFunLike.congr_fun H p
  have hFz : F z = (QuadraticAlgebra.omega : Q') := by
    rw [show z = I QuadraticAlgebra.omega from rfl, hF]
    exact QuadraticAlgebra.mapRingHom_omega _ _ _
  apply AlgEquiv.ofAlgHom F G
  · apply AlgHom.ext
    intro q
    change F (G q) = q
    rw [hG, map_add, map_mul, hFτ, hFτ, hFz]
    simpa [Algebra.smul_def] using QuadraticAlgebra.re_smul_add_im_smul q
  · apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro q
    change G (F (I q)) = I q
    rw [hF, hG]
    change τ (q.re.map (algebraMap A B)) + τ (q.im.map (algebraMap A B)) * z = I q
    rw [hτ, hτ]
    simp only [z, ← map_mul, ← map_add]
    congr 1
    simpa [Algebra.smul_def] using QuadraticAlgebra.re_smul_add_im_smul q

/-- Scalar extension commutes with forming the section quotient in the polynomial chart. -/
noncomputable def polynomialSectionBaseChange (ε : A) (c f g : A[X]) :
    B ⊗[A] PolynomialSection ε c f g ≃ₐ[B]
      PolynomialSection (algebraMap A B ε) (c.map (algebraMap A B))
        (f.map (algebraMap A B)) (g.map (algebraMap A B)) := by
  let Q := PolynomialChart ε c
  let s : Q := ⟨f, g⟩
  let J := Ideal.span {s}
  let I : Q →ₐ[A] B ⊗[A] Q := Algebra.TensorProduct.includeRight
  let E := polynomialQuadraticBaseChange B c (-C ε)
  have he : E (I s) =
      (⟨f.map (algebraMap A B), g.map (algebraMap A B)⟩ :
        QuadraticAlgebra B[X] (c.map (algebraMap A B)) ((-C ε).map (algebraMap A B))) := by
    change (1 : B) • polynomialQuadraticMap B c (-C ε) s = _
    rw [one_smul]
    rfl
  change B ⊗[A] (Q ⧸ J) ≃ₐ[B] _
  have E' := (Algebra.TensorProduct.tensorQuotientEquiv (R := A) B Q B J).trans
    (Ideal.quotientEquivAlg (J.map I.toRingHom)
      (Ideal.span {E (I s)}) E (by rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]; rfl))
  rw [he] at E'
  let C' (d : B[X]) := QuadraticAlgebra B[X] (c.map (algebraMap A B)) d
  let S' (d : B[X]) : Type _ := C' d ⧸
    Ideal.span {(⟨f.map (algebraMap A B), g.map (algebraMap A B)⟩ : C' d)}
  change B ⊗[A] (Q ⧸ J) ≃ₐ[B] S' (-C (algebraMap A B ε))
  have heq : (-C ε).map (algebraMap A B) = -C (algebraMap A B ε) := by
    simp
  rw [← heq]
  exact E'

/-- Étaleness of the chart can be checked after faithfully flat scalar extension. -/
theorem etale_polynomialSection_of_faithfullyFlat [Module.FaithfullyFlat A B]
    (ε : A) (c f g : A[X])
    (h : let ρ := algebraMap A B
         Algebra.Etale B (PolynomialSection (ρ ε) (c.map ρ) (f.map ρ) (g.map ρ))) :
    Algebra.Etale A (PolynomialSection ε c f g) := by
  let ρ := algebraMap A B
  have : Algebra.Etale B (PolynomialSection (ρ ε) (c.map ρ) (f.map ρ) (g.map ρ)) := h
  have : Algebra.Etale B (B ⊗[A] PolynomialSection ε c f g) :=
    Algebra.Etale.of_equiv (polynomialSectionBaseChange B ε c f g).symm
  exact Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat B

end BaseChange

/-- An étale specialization of a finite free chart over a local base certifies étaleness. -/
theorem etale_polynomialSection_of_residue [IsLocalRing A] (ε : A) (c f g : A[X])
    [Module.Finite A (PolynomialSection ε c f g)] [Module.Free A (PolynomialSection ε c f g)]
    (h : let ρ := algebraMap A (IsLocalRing.ResidueField A)
         Algebra.Etale (IsLocalRing.ResidueField A)
           (PolynomialSection (ρ ε) (c.map ρ) (f.map ρ) (g.map ρ))) :
    Algebra.Etale A (PolynomialSection ε c f g) := by
  let ρ := algebraMap A (IsLocalRing.ResidueField A)
  have : Algebra.Etale (IsLocalRing.ResidueField A)
      (PolynomialSection (ρ ε) (c.map ρ) (f.map ρ) (g.map ρ)) := h
  exact etale_of_finite_free_residue _ <| Algebra.Etale.of_equiv
    (polynomialSectionBaseChange (IsLocalRing.ResidueField A) ε c f g).symm

section Fibre

variable {K : Type*} [Field K]

/-- The section `a - bxⁿ` with `b ≠ 0` is defined by the monic equation `xⁿ = a/b`. -/
noncomputable def polynomialSectionEquivSlope (ε : K) (c : K[X]) (a b : K) (hb : b ≠ 0)
    (n : ℕ) :
    PolynomialSection ε c (C a - C b * X ^ n) 0 ≃ₐ[K]
      PolynomialSection ε c (X ^ n - C (a / b)) 0 := by
  let t : PolynomialChart ε c := algebraMap K _ (-b)
  have ht : IsUnit t := (IsUnit.mk0 _ (neg_ne_zero.mpr hb)).map (algebraMap K _)
  have he : (⟨C a - C b * X ^ n, 0⟩ : PolynomialChart ε c) =
      t * ⟨X ^ n - C (a / b), 0⟩ := by
    apply QuadraticAlgebra.ext
    · change C a - C b * X ^ n = C (-b) * (X ^ n - C (a / b)) + c * 0 * 0
      rw [mul_zero, add_zero, map_neg, neg_mul, mul_sub, neg_sub,
        ← map_mul, show b * (a / b) = a by field_simp]
    · have hti : t.im = 0 := rfl
      simp only [QuadraticAlgebra.im_mul, hti, mul_zero, zero_mul, add_zero]
  have hi := (congrArg (fun z : PolynomialChart ε c => Ideal.span {z}) he).trans
    (Ideal.span_singleton_mul_left_unit ht _)
  exact Ideal.quotientEquivAlgOfEq K hi

private theorem root_pow_eq (u : K) (n : ℕ) :
    AdjoinRoot.root ((X : K[X]) ^ n - C u) ^ n =
      algebraMap K _ u := by
  let p := (X : K[X]) ^ n - C u
  have H := AdjoinRoot.eval₂_root p
  change p.eval₂ (algebraMap K (AdjoinRoot p)) (AdjoinRoot.root p) = 0 at H
  exact sub_eq_zero.mp (by simpa only [p, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] using H)

private theorem etale_polynomialSection_slope (ε u : K) (n : ℕ) (c : K[X])
    (hu : u ≠ 0) (hn : (n : K) ≠ 0)
    (hdisc : IsUnit (AdjoinRoot.mk (X ^ n - C u) (-C ε) ^ 2 +
      4 * AdjoinRoot.mk (X ^ n - C u) c)) :
    Algebra.Etale K (PolynomialSection ε c (X ^ n - C u) 0) := by
  have hn' : n ≠ 0 := fun h => hn (by simp [h])
  let p := (X : K[X]) ^ n - C u
  let B := AdjoinRoot p
  let D := QuadraticAlgebra B (AdjoinRoot.mk p c) (AdjoinRoot.mk p (-C ε))
  have : Algebra.Etale K B := (monic_X_pow_sub_C u hn').etale_adjoinRoot_iff.mpr
    (separable_X_pow_sub_C_unit (Units.mk0 u hu) (IsUnit.mk0 _ hn))
  have : Algebra.Etale B D := etale_quadratic_of_isUnit _ _ hdisc
  have : Algebra.Etale K D := Algebra.Etale.comp K B D
  exact Algebra.Etale.of_equiv (polynomialSectionEquiv ε c p).symm

/-- For `z² = x³ - x`, an odd monic slope with `u ≠ 0, ±1` has étale section algebra. -/
theorem etale_polynomialSection_odd (u : K) (n : ℕ) (ho : Odd n) (hn : (n : K) ≠ 0)
    (h2 : (2 : K) ≠ 0) (hu : u ≠ 0) (hp : u ≠ 1) (hm : u ≠ -1) :
    Algebra.Etale K (PolynomialSection (0 : K) (X ^ 3 - X) (X ^ n - C u) 0) := by
  apply etale_polynomialSection_slope _ _ _ _ hu hn
  let p := (X : K[X]) ^ n - C u
  let x := AdjoinRoot.root p
  have hx : x ^ n = algebraMap K (AdjoinRoot p) u := root_pow_eq u n
  have hn' : n ≠ 0 := fun h => hn (by simp [h])
  have ux : IsUnit x := (isUnit_pow_iff hn').mp (hx.symm ▸ (IsUnit.mk0 u hu).map (algebraMap K _))
  have ux₁ : IsUnit (x - 1) := by
    apply isUnit_of_dvd_unit (y := x ^ n - 1)
    · simpa only [one_pow] using sub_dvd_pow_sub_pow x 1 n
    · rw [hx, ← map_one (algebraMap K (AdjoinRoot p)), ← map_sub]
      exact (IsUnit.mk0 _ (sub_ne_zero.mpr hp)).map (algebraMap K _)
  have ux₂ : IsUnit (x + 1) := by
    apply isUnit_of_dvd_unit (y := x ^ n + 1)
    · simpa only [one_pow] using ho.add_dvd_pow_add_pow x 1
    · rw [hx, ← map_one (algebraMap K (AdjoinRoot p)), ← map_add]
      exact (IsUnit.mk0 _ (fun h => hm (eq_neg_of_add_eq_zero_left h))).map (algebraMap K _)
  have h4 : IsUnit (4 : AdjoinRoot p) := by
    have H := ((IsUnit.mk0 2 h2).map (algebraMap K (AdjoinRoot p))).pow 2
    rw [map_ofNat, show (2 : AdjoinRoot p) ^ 2 = 4 by norm_num] at H
    exact H
  change IsUnit (AdjoinRoot.mk p (-C 0) ^ 2 + 4 * AdjoinRoot.mk p (X ^ 3 - X))
  rw [map_zero, neg_zero, map_zero, zero_pow (by decide : 2 ≠ 0), zero_add, map_sub, map_pow]
  change IsUnit (4 * (x ^ 3 - x))
  rw [show x ^ 3 - x = x * (x - 1) * (x + 1) by ring]
  exact h4.mul ((ux.mul ux₁).mul ux₂)

/-- For `z² + z = x³`, the odd slope test works in every characteristic. -/
theorem etale_polynomialSection_even (u : K) (n : ℕ) (ho : Odd n) (hn : (n : K) ≠ 0)
    (hu : u ≠ 0) (hd : (1 : K) + 4 ^ n * u ^ 3 ≠ 0) :
    Algebra.Etale K (PolynomialSection (1 : K) (X ^ 3) (X ^ n - C u) 0) := by
  apply etale_polynomialSection_slope _ _ _ _ hu hn
  let p := (X : K[X]) ^ n - C u
  let x := AdjoinRoot.root p
  have hx : x ^ n = algebraMap K (AdjoinRoot p) u := root_pow_eq u n
  change IsUnit (AdjoinRoot.mk p (-C 1) ^ 2 + 4 * AdjoinRoot.mk p (X ^ 3))
  simp only [map_neg, map_one, neg_sq, one_pow, map_pow]
  change IsUnit (1 + 4 * x ^ 3)
  apply isUnit_of_dvd_unit (y := 1 ^ n + (4 * x ^ 3) ^ n)
    (ho.add_dvd_pow_add_pow 1 (4 * x ^ 3))
  rw [one_pow, mul_pow, ← pow_mul, Nat.mul_comm 3 n, pow_mul, hx]
  simpa only [map_add, map_one, map_mul, map_ofNat, map_pow] using
    (IsUnit.mk0 _ hd).map (algebraMap K (AdjoinRoot p))

/-- The case `z² = x³ - x` of the scalar-section fibre, written with its original equation. -/
theorem etale_polynomialSection_slope_odd (a b : K) (hb : b ≠ 0) (n : ℕ) (ho : Odd n)
    (hn : (n : K) ≠ 0) (h2 : (2 : K) ≠ 0)
    (hu : a / b ≠ 0) (hp : a / b ≠ 1) (hm : a / b ≠ -1) :
    Algebra.Etale K (PolynomialSection (0 : K) (X ^ 3 - X) (C a - C b * X ^ n) 0) := by
  have := etale_polynomialSection_odd (a / b) n ho hn h2 hu hp hm
  exact Algebra.Etale.of_equiv (polynomialSectionEquivSlope 0 (X ^ 3 - X) a b hb n).symm

/-- The case `z² + z = x³` of the scalar-section fibre, written with its original equation. -/
theorem etale_polynomialSection_slope_even (a b : K) (hb : b ≠ 0) (n : ℕ) (ho : Odd n)
    (hn : (n : K) ≠ 0) (hu : a / b ≠ 0) (hd : (1 : K) + 4 ^ n * (a / b) ^ 3 ≠ 0) :
    Algebra.Etale K (PolynomialSection (1 : K) (X ^ 3) (C a - C b * X ^ n) 0) := by
  have := etale_polynomialSection_even (a / b) n ho hn hu hd
  exact Algebra.Etale.of_equiv (polynomialSectionEquivSlope 1 (X ^ 3) a b hb n).symm

end Fibre

end DartLean.J2JapaneseSection

end

section

/-! ## Division by a section on the polynomial chart

Each section class has a unique representative with both polynomial degrees below the section
degree. The weight on the second coordinate is three larger than on the first coordinate, so both
off-diagonal terms of multiplication by the section lower the weight.
-/

namespace DartLean.J2JapaneseSection

open Polynomial

variable {A : Type*} [CommRing A]

private theorem natDegree_sub_lt_of_coeff_eq {p q : A[X]} {n : ℕ} (hn : 0 < n)
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) (he : p.coeff n = q.coeff n) :
    (p - q).natDegree < n := by
  apply (Nat.le_sub_one_iff_lt hn).mp
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_sub]
  by_cases h : k = n
  · rw [h, he, sub_self]
  · have hkn : n < k := by omega
    rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hkn),
      coeff_eq_zero_of_natDegree_lt (hq.trans_lt hkn), sub_zero]

private def divisionWeight (n d w : ℕ) : ℕ := if n ≤ d then 2 * d + w else 0

private theorem divisionWeight_mono (n w : ℕ) : Monotone (fun d => divisionWeight n d w) := by
  intro i j hij
  change divisionWeight n i w ≤ divisionWeight n j w
  by_cases hi : n ≤ i
  · simp only [divisionWeight, ite_eq_left hi, ite_eq_left (hi.trans hij)]
    omega
  · simp [divisionWeight, hi]

private theorem divisionWeight_lt {n d e w : ℕ} (hd : d < e) (h : n ≤ e) (_he : 0 < e) :
    divisionWeight n d w < divisionWeight n e w := by
  simp only [divisionWeight, ite_eq_left h]
  split <;> omega

private theorem section_re_im (ε : A) (c f g : A[X]) (v : PolynomialChart ε c) :
    ((⟨f, g⟩ : PolynomialChart ε c) * v).re = f * v.re + (c * g) * v.im ∧
    ((⟨f, g⟩ : PolynomialChart ε c) * v).im = g * v.re + (f - C ε * g) * v.im := by
  constructor
  · rfl
  · change f * v.im + g * v.re + (-C ε) * g * v.im = _
    ring

private theorem section_diagonal (ε : A) {f g : A[X]} {n : ℕ}
    (hn : 2 ≤ n) (hf : f.natDegree = n) (hg : g.natDegree ≤ n - 2) :
    (f - C ε * g).natDegree = n ∧ (f - C ε * g).leadingCoeff = f.leadingCoeff := by
  have H := (natDegree_C_mul_le ε g).trans hg
  have hlt : (C ε * g).natDegree < f.natDegree := by omega
  exact ⟨(natDegree_sub_eq_left_of_natDegree_lt hlt).trans hf,
    leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt)⟩

private theorem natDegree_section_mul_ge [Nontrivial A] (ε : A) {c f g : A[X]} {n : ℕ}
    (hn : 2 ≤ n) (hf : f.natDegree = n) (hg : g.natDegree ≤ n - 2) (hc : c.natDegree ≤ 3)
    (u : Aˣ) (hu : f.leadingCoeff = u) (v : PolynomialChart ε c) (hv : v ≠ 0) :
    let w := (⟨f, g⟩ : PolynomialChart ε c) * v
    n ≤ w.re.natDegree ∨ n ≤ w.im.natDegree := by
  let k := v.re.natDegree
  let l := v.im.natDegree
  by_cases h : v.im = 0 ∨ l + 1 < k
  · left
    have hr : v.re ≠ 0 := by
      intro hr
      have hk : k = 0 := by simp [k, hr]
      exact h.elim (fun hi => hv (QuadraticAlgebra.ext hr hi)) (by omega)
    have H : (f * v.re).natDegree = n + k := by
      rw [natDegree_mul', hf]
      rw [hu]
      have H : v.re.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp hr
      simpa only [mul_zero] using (Units.mul_right_inj u).ne.mpr H
    rw [(section_re_im ε c f g v).1]
    rcases h with hi | hi
    · simp [hi, H]
    · have hcl : (c * g * v.im).natDegree ≤ n + 1 + l :=
        natDegree_mul_le.trans (Nat.add_le_add_right (natDegree_mul_le.trans (by omega)) _)
      rw [natDegree_add_eq_left_of_natDegree_lt (by omega), H]
      omega
  · right
    have hi : v.im ≠ 0 := fun he => h (Or.inl he)
    have hl : k ≤ l + 1 := by omega
    have hd := section_diagonal ε hn hf hg
    have H : ((f - C ε * g) * v.im).natDegree = n + l := by
      rw [natDegree_mul', hd.1]
      rw [hd.2, hu]
      have H : v.im.leadingCoeff ≠ 0 := mt leadingCoeff_eq_zero.mp hi
      simpa only [mul_zero] using (Units.mul_right_inj u).ne.mpr H
    have hgl : (g * v.re).natDegree ≤ n - 2 + k :=
      natDegree_mul_le.trans (Nat.add_le_add_right hg _)
    rw [(section_re_im ε c f g v).2,
      natDegree_add_eq_right_of_natDegree_lt (by omega), H]
    omega

private theorem exists_cancelLeading (u : Aˣ) {f p : A[X]} {n d : ℕ}
    (hn : 0 < n) (hf : f.natDegree = n) (hu : f.leadingCoeff = u)
    (hp : p.natDegree = d) (hd : n ≤ d) :
    ∃ r : A[X], r.natDegree ≤ d - n ∧ (p - f * r).natDegree < d := by
  let a := (↑u⁻¹ : A) * p.coeff d
  let r := monomial (d - n) a
  have hr : r.natDegree ≤ d - n := natDegree_monomial_le _
  refine ⟨r, hr, natDegree_sub_lt_of_coeff_eq (hn.trans_le hd) hp.le ?_ ?_⟩
  · exact natDegree_mul_le.trans (by omega)
  · calc
      p.coeff d = (f * r).coeff (n + (d - n)) := by
        change _ = (f * monomial (d - n) a).coeff (n + (d - n))
        rw [coeff_mul_monomial]
        have hfn : f.coeff n = ↑u := by rw [← hf, coeff_natDegree, hu]
        rw [hfn]
        simp [a, ← mul_assoc]
      _ = (f * r).coeff d := by rw [show n + (d - n) = d by omega]

private theorem polynomialSection_has_low_representative (ε : A) {c f g : A[X]} {n : ℕ}
    (hn : 2 ≤ n) (hf : f.natDegree = n) (hg : g.natDegree ≤ n - 2) (hc : c.natDegree ≤ 3)
    (u : Aˣ) (hu : f.leadingCoeff = u) (v : PolynomialChart ε c) :
    let I : Ideal (PolynomialChart ε c) := Ideal.span {⟨f, g⟩}
    ∃ w : PolynomialChart ε c, w.re.natDegree < n ∧ w.im.natDegree < n ∧
      Ideal.Quotient.mk I w = Ideal.Quotient.mk I v := by
  let s : PolynomialChart ε c := ⟨f, g⟩
  let q : PolynomialChart ε c →+* PolynomialSection ε c f g := Ideal.Quotient.mk (Ideal.span {s})
  have hs : q s = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton s))
  let wt (v : PolynomialChart ε c) :=
    max (divisionWeight n v.re.natDegree 0) (divisionWeight n v.im.natDegree 3)
  have hwt (y : PolynomialChart ε c) :
      wt y = max (divisionWeight n y.re.natDegree 0) (divisionWeight n y.im.natDegree 3) := rfl
  change ∃ w : PolynomialChart ε c, w.re.natDegree < n ∧ w.im.natDegree < n ∧ q w = q v
  induction v using WellFounded.induction (measure wt).wf with
  | h v IH =>
    let k := v.re.natDegree
    let l := v.im.natDegree
    have reduce (r : PolynomialChart ε c) (h : wt (v - s * r) < wt v) :
        ∃ w : PolynomialChart ε c,
          w.re.natDegree < n ∧ w.im.natDegree < n ∧ q w = q v := by
      obtain ⟨w, hw₁, hw₂, hw⟩ := IH (v - s * r) h
      rw [map_sub, map_mul, hs, zero_mul, sub_zero] at hw
      exact ⟨w, hw₁, hw₂, hw⟩
    by_cases h0 : k < n ∧ l < n
    · exact ⟨v, h0.1, h0.2, rfl⟩
    have hne : divisionWeight n k 0 ≠ divisionWeight n l 3 := by
      dsimp [divisionWeight]
      split <;> split <;> omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hln : n ≤ l := by
        by_contra hl
        simp [divisionWeight, hl] at hlt
      obtain ⟨r, hr, hcancel⟩ :=
        exists_cancelLeading u (by omega : 0 < n) (section_diagonal ε hn hf hg).1
          ((section_diagonal ε hn hf hg).2.trans hu) (rfl : v.im.natDegree = l) hln
      apply reduce (⟨0, r⟩ : PolynomialChart ε c)
      change wt (v - s * ⟨0, r⟩) < max (divisionWeight n k 0) (divisionWeight n l 3)
      rw [max_eq_right hlt.le, hwt, max_lt_iff]
      have hR : (v - s * ⟨0, r⟩).re = v.re - c * g * r := by
        change v.re - (s * ⟨0, r⟩).re = _
        rw [(section_re_im ε c f g (⟨0, r⟩ : PolynomialChart ε c)).1, mul_zero, zero_add]
      have hI : (v - s * ⟨0, r⟩).im = v.im - (f - C ε * g) * r := by
        change v.im - (s * ⟨0, r⟩).im = _
        rw [(section_re_im ε c f g (⟨0, r⟩ : PolynomialChart ε c)).2, mul_zero, zero_add]
      rw [hR, hI]
      refine ⟨?_, divisionWeight_lt hcancel hln (by omega)⟩
      have hcg : (c * g).natDegree ≤ n + 1 := natDegree_mul_le.trans (by omega)
      have hcr : (c * g * r).natDegree ≤ l + 1 :=
        natDegree_mul_le.trans ((Nat.add_le_add hcg hr).trans (by omega))
      have hRdeg : (v.re - c * g * r).natDegree ≤ max k (l + 1) :=
        (natDegree_sub_le ..).trans (max_le_max le_rfl hcr)
      have hw : divisionWeight n (l + 1) 0 < divisionWeight n l 3 := by
        simp only [divisionWeight, ite_eq_left hln, ite_eq_left (by omega : n ≤ l + 1)]
        omega
      exact (divisionWeight_mono n 0 hRdeg).trans_lt <| by
        rcases le_total k (l + 1) with hi | hi
        · rwa [max_eq_right hi]
        · rwa [max_eq_left hi]
    · have hkn : n ≤ k := by
        by_contra hk
        simp [divisionWeight, hk] at hgt
      obtain ⟨r, hr, hcancel⟩ :=
        exists_cancelLeading u (by omega : 0 < n) hf hu (rfl : v.re.natDegree = k) hkn
      apply reduce (⟨r, 0⟩ : PolynomialChart ε c)
      change wt (v - s * ⟨r, 0⟩) < max (divisionWeight n k 0) (divisionWeight n l 3)
      rw [max_eq_left hgt.le, hwt, max_lt_iff]
      have hR : (v - s * ⟨r, 0⟩).re = v.re - f * r := by
        change v.re - (s * ⟨r, 0⟩).re = _
        rw [(section_re_im ε c f g (⟨r, 0⟩ : PolynomialChart ε c)).1, mul_zero, add_zero]
      have hI : (v - s * ⟨r, 0⟩).im = v.im - g * r := by
        change v.im - (s * ⟨r, 0⟩).im = _
        rw [(section_re_im ε c f g (⟨r, 0⟩ : PolynomialChart ε c)).2, mul_zero, add_zero]
      rw [hR, hI]
      refine ⟨divisionWeight_lt hcancel hkn (by omega), ?_⟩
      have hgr : (g * r).natDegree ≤ k - 2 :=
        natDegree_mul_le.trans ((Nat.add_le_add hg hr).trans (by omega))
      have hIdeg : (v.im - g * r).natDegree ≤ max l (k - 2) :=
        (natDegree_sub_le ..).trans (max_le_max le_rfl hgr)
      have hw : divisionWeight n (k - 2) 3 < divisionWeight n k 0 := by
        simp only [divisionWeight, ite_eq_left hkn]
        split <;> omega
      exact (divisionWeight_mono n 3 hIdeg).trans_lt <| by
        rcases le_total l (k - 2) with hi | hi
        · rwa [max_eq_right hi]
        · rwa [max_eq_left hi]

private theorem natDegree_lt_of_mem_degreeLT {n : ℕ} (hn : 0 < n) {p : A[X]}
    (h : p ∈ degreeLT A n) : p.natDegree < n := by
  by_cases hp : p = 0
  · simpa [hp] using hn
  · exact (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp h)

private theorem mem_degreeLT_of_natDegree_lt {n : ℕ} {p : A[X]}
    (h : p.natDegree < n) : p ∈ degreeLT A n :=
  mem_degreeLT.mpr (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr h))

/-- The basis of the section consists of the classes of `xⁱ` and `xⁱ z` for `i < n`. -/
@[no_expose] noncomputable def polynomialSectionBasis [Nontrivial A] (ε : A) {c f g : A[X]} {n : ℕ}
    (hn : 2 ≤ n) (hf : f.natDegree = n) (hg : g.natDegree ≤ n - 2)
    (hc : c.natDegree ≤ 3) (hu : IsUnit f.leadingCoeff) :
    Module.Basis (Fin (n + n)) A (PolynomialSection ε c f g) := by
  let s : PolynomialChart ε c := ⟨f, g⟩
  let I : Ideal (PolynomialChart ε c) := Ideal.span {s}
  let D := degreeLT A n
  let L : D × D →ₗ[A] PolynomialChart ε c :=
    { toFun := fun v => ⟨v.1, v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let P := (Ideal.Quotient.mkₐ A I).toLinearMap.comp L
  have P_apply (v : D × D) : P v = Ideal.Quotient.mk I (L v) := rfl
  let u := hu.unit
  have hu' : f.leadingCoeff = ↑u := hu.unit_spec.symm
  have hinj : Function.Injective P := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have H := Ideal.Quotient.eq_zero_iff_mem.mp ((P_apply v).symm.trans hv)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp H
    have hw₁ : (L v).re.natDegree < n := natDegree_lt_of_mem_degreeLT (by omega) v.1.property
    have hw₂ : (L v).im.natDegree < n := natDegree_lt_of_mem_degreeLT (by omega) v.2.property
    have hr0 : r = 0 := by
      by_contra h
      have H := natDegree_section_mul_ge ε hn hf hg hc u hu' r h
      change L v = s * r at hr
      rw [← hr] at H
      omega
    rw [hr0, mul_zero] at hr
    exact Prod.ext (Subtype.ext (congrArg QuadraticAlgebra.re hr))
      (Subtype.ext (congrArg QuadraticAlgebra.im hr))
  have hsurj : Function.Surjective P := by
    intro t
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨w, hw₁, hw₂, hw⟩ :=
      polynomialSection_has_low_representative ε hn hf hg hc u hu' v
    exact ⟨(⟨w.re, mem_degreeLT_of_natDegree_lt hw₁⟩,
      ⟨w.im, mem_degreeLT_of_natDegree_lt hw₂⟩), hw⟩
  exact (degreeLT.basisProd A n n).map (LinearEquiv.ofBijective P ⟨hinj, hsurj⟩)

/-- The finite-coordinate chart is free over the base under the chart's degree bounds. -/
theorem free_polynomialSection [Nontrivial A] (ε : A) {c f g : A[X]} {n : ℕ}
    (hn : 2 ≤ n) (hf : f.natDegree = n) (hg : g.natDegree ≤ n - 2)
    (hc : c.natDegree ≤ 3) (hu : IsUnit f.leadingCoeff) :
    Module.Free A (PolynomialSection ε c f g) :=
  Module.Free.of_basis (polynomialSectionBasis ε hn hf hg hc hu)

/-- The coefficient bounds and an étale closed fibre imply that the chart is étale. -/
theorem etale_polynomialSection_of_residue_degree [IsLocalRing A] (ε : A)
    {c f g : A[X]} {n : ℕ} (hn : 2 ≤ n) (hf : f.natDegree = n) (hg : g.natDegree ≤ n - 2)
    (hc : c.natDegree ≤ 3) (hu : IsUnit f.leadingCoeff)
    (h : let ρ := algebraMap A (IsLocalRing.ResidueField A)
         Algebra.Etale (IsLocalRing.ResidueField A)
           (PolynomialSection (ρ ε) (c.map ρ) (f.map ρ) (g.map ρ))) :
    Algebra.Etale A (PolynomialSection ε c f g) := by
  let b := polynomialSectionBasis ε hn hf hg hc hu
  have : Module.Free A (PolynomialSection ε c f g) := Module.Free.of_basis b
  have : Module.Finite A (PolynomialSection ε c f g) := Module.Finite.of_basis b
  exact etale_polynomialSection_of_residue ε c f g h

/-- The closed-fibre check for a local chart may be made over any faithfully flat extension
of the residue field, in particular over a larger field containing it. -/
theorem etale_polynomialSection_of_residue_extension [IsLocalRing A] (K : Type*) [CommRing K]
    [Algebra (IsLocalRing.ResidueField A) K] [Module.FaithfullyFlat (IsLocalRing.ResidueField A) K]
    (ε : A) {c f g : A[X]} {n : ℕ} (hn : 2 ≤ n) (hf : f.natDegree = n)
    (hg : g.natDegree ≤ n - 2) (hc : c.natDegree ≤ 3) (hu : IsUnit f.leadingCoeff)
    (h : let ρ := (algebraMap (IsLocalRing.ResidueField A) K).comp
           (algebraMap A (IsLocalRing.ResidueField A))
         Algebra.Etale K (PolynomialSection (ρ ε) (c.map ρ) (f.map ρ) (g.map ρ))) :
    Algebra.Etale A (PolynomialSection ε c f g) := by
  apply etale_polynomialSection_of_residue_degree ε hn hf hg hc hu
  let ρ := algebraMap A (IsLocalRing.ResidueField A)
  apply etale_polynomialSection_of_faithfullyFlat K (ρ ε) (c.map ρ) (f.map ρ) (g.map ρ)
  change Algebra.Etale K
    (PolynomialSection ((algebraMap (IsLocalRing.ResidueField A) K) (ρ ε))
      ((c.map ρ).map (algebraMap (IsLocalRing.ResidueField A) K))
      ((f.map ρ).map (algebraMap (IsLocalRing.ResidueField A) K))
      ((g.map ρ).map (algebraMap (IsLocalRing.ResidueField A) K)))
  rw [map_map, map_map, map_map]
  exact h

end DartLean.J2JapaneseSection

end

section

/-! ## Quadratic polynomial quotients as towers of monic simple extensions -/

namespace DartLean.J2JapaneseSection

open Polynomial

variable {A : Type*} [CommRing A]

/-- Imposing a scalar polynomial on a quadratic polynomial algebra reduces both coordinates
by the same polynomial. -/
noncomputable def scalarQuadraticQuotientEquiv (c e p : A[X]) :
    (QuadraticAlgebra A[X] c e ⧸ Ideal.span {(⟨p, 0⟩ : QuadraticAlgebra A[X] c e)}) ≃ₐ[A]
      QuadraticAlgebra (AdjoinRoot p) (AdjoinRoot.mk p c) (AdjoinRoot.mk p e) := by
  let φ : QuadraticAlgebra A[X] c e →ₐ[A]
      QuadraticAlgebra (AdjoinRoot p) (AdjoinRoot.mk p c) (AdjoinRoot.mk p e) :=
    { QuadraticAlgebra.mapRingHom (AdjoinRoot.mk p) c e with
      commutes' := fun _ => rfl }
  have hsurj : Function.Surjective φ :=
    QuadraticAlgebra.mapRingHom_surjective _ _ _ Ideal.Quotient.mk_surjective
  have hk : Ideal.span {(⟨p, 0⟩ : QuadraticAlgebra A[X] c e)} = RingHom.ker φ.toRingHom := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change (⟨p, 0⟩ : QuadraticAlgebra A[X] c e) ∣ x ↔ _ = 0
    rw [QuadraticAlgebra.ext_iff]
    change _ ↔ AdjoinRoot.mk p x.re = 0 ∧ AdjoinRoot.mk p x.im = 0
    rw [AdjoinRoot.mk_eq_zero, AdjoinRoot.mk_eq_zero]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨y.re, by simp⟩, ⟨y.im, by simp⟩⟩
    · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
      exact ⟨⟨r, s⟩, by ext <;> simp [hr, hs]⟩
  exact (Ideal.quotientEquivAlgOfEq A hk).trans (Ideal.quotientKerAlgEquivOfSurjective hsurj)

/-- The chart tower resulting from imposing the monic slope equation on the base. -/
noncomputable def scalarQuadraticQuotientEquivTower (c e p : A[X]) :
    (QuadraticAlgebra A[X] c e ⧸ Ideal.span {(⟨p, 0⟩ : QuadraticAlgebra A[X] c e)}) ≃ₐ[A]
      AdjoinRoot (X ^ 2 - C (AdjoinRoot.mk p e) * X - C (AdjoinRoot.mk p c)) :=
  (scalarQuadraticQuotientEquiv c e p).trans
    ((quadraticAdjoinRootEquiv (AdjoinRoot.mk p c) (AdjoinRoot.mk p e)).symm.restrictScalars A)

/-- A slope equation with invertible top coefficient can be made monic over any base. -/
noncomputable def scalarQuadraticQuotientEquivSlope (c e : A[X])
    (a b u : A) (hb : IsUnit b) (hu : b * u = a) (n : ℕ) :
    (QuadraticAlgebra A[X] c e ⧸ Ideal.span {(⟨C a - C b * X ^ n, 0⟩ :
      QuadraticAlgebra A[X] c e)}) ≃ₐ[A]
      (QuadraticAlgebra A[X] c e ⧸ Ideal.span {(⟨X ^ n - C u, 0⟩ :
      QuadraticAlgebra A[X] c e)}) := by
  let Q := QuadraticAlgebra A[X] c e
  let t : Q := algebraMap A _ (-b)
  have ht : IsUnit t := hb.neg.map (algebraMap A _)
  have he : (⟨C a - C b * X ^ n, 0⟩ : Q) = t * ⟨X ^ n - C u, 0⟩ := by
    apply QuadraticAlgebra.ext
    · change C a - C b * X ^ n = C (-b) * (X ^ n - C u) + c * 0 * 0
      rw [mul_zero, add_zero, map_neg, neg_mul, mul_sub, neg_sub, ← map_mul, hu]
    · change 0 = (t * (⟨X ^ n - C u, 0⟩ : QuadraticAlgebra A[X] c e)).im
      rw [QuadraticAlgebra.im_mul]
      change 0 = t.re * 0 + 0 * (X ^ n - C u) + e * 0 * 0
      simp only [mul_zero, zero_mul, add_zero]
  have hi := (congrArg (fun z : Q => Ideal.span {z}) he).trans
    (Ideal.span_singleton_mul_left_unit ht _)
  exact Ideal.quotientEquivAlgOfEq A hi

end DartLean.J2JapaneseSection

end

section

/-! ## Height-one tests for the specialized section algebra

A uniformizer on either chart gives a monic Eisenstein extension by the slope equation.
The quadratics over the resulting ring are Eisenstein at infinity, and Eisenstein or étale
at the origin. On the unit-slope locus, the first extension is finite étale.
-/

namespace DartLean.J2JapaneseSection

open IsLocalRing Polynomial
open scoped TensorProduct nonZeroDivisors

variable {V : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

/-- A monic, nonconstant Eisenstein polynomial gives a DVR whose uniformizer is its root. -/
theorem dvr_adjoinRoot_eisenstein {f : V[X]} (hm : f.Monic) (hd : 0 < f.natDegree)
    (he : f.IsEisensteinAt (maximalIdeal V)) :
    ∃ _ : IsDomain (AdjoinRoot f),
      IsDiscreteValuationRing (AdjoinRoot f) ∧ Irreducible (AdjoinRoot.root f) := by
  have : IsDomain (AdjoinRoot f) :=
    AdjoinRoot.isDomain_of_prime
      (irreducible_iff_prime.mp (he.irreducible ((maximalIdeal.isMaximal V).isPrime) hm.isPrimitive hd))
  have : FaithfulSMul V (AdjoinRoot f) :=
    (faithfulSMul_iff_algebraMap_injective V (AdjoinRoot f)).mpr
      (AdjoinRoot.of.injective_of_monic_of_degree_pos hm (natDegree_pos_iff_degree_pos.mp hd))
  have hr : aeval (AdjoinRoot.root f) f = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  exact ⟨inferInstance,
    he.isDiscreteValuationRing_of_adjoin_eq_top hr AdjoinRoot.adjoinRoot_eq_top,
    he.irreducible_of_adjoin_eq_top hr AdjoinRoot.adjoinRoot_eq_top⟩

/-- Adjoining a positive-degree root of a uniformizer gives a DVR. -/
theorem dvr_adjoinRoot_slope {a : V} (ha : Irreducible a) {n : ℕ} (hn : 0 < n) :
    ∃ _ : IsDomain (AdjoinRoot (X ^ n - C a)),
      IsDiscreteValuationRing (AdjoinRoot (X ^ n - C a)) ∧
        Irreducible (AdjoinRoot.root (X ^ n - C a)) := by
  have hd : (X ^ n - C a : V[X]).natDegree = n := natDegree_X_pow_sub_C a
  exact dvr_adjoinRoot_eisenstein (monic_X_pow_sub_C _ (Nat.ne_of_gt hn)) (by rw [hd]; exact hn)
    (TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible ha hn)

private theorem irreducible_neg_of_irreducible {R : Type*} [CommRing R] {a : R}
    (h : Irreducible a) : Irreducible (-a) :=
  Associated.irreducible ⟨-1, mul_neg_one a⟩ h

/-- A quadratic with linear coefficient in the maximal ideal and a uniformizer
as its constant coefficient gives a DVR. -/
theorem dvr_adjoinRoot_quadratic {a c : V} (ha : a ∈ maximalIdeal V) (hc : Irreducible c) :
    ∃ _ : IsDomain (AdjoinRoot (X ^ 2 + C a * X + C c)),
      IsDiscreteValuationRing (AdjoinRoot (X ^ 2 + C a * X + C c)) := by
  have hq := isMonicOfDegree_add_add_two a c
  have hd : 0 < (X ^ 2 + C a * X + C c : V[X]).natDegree := by rw [hq.natDegree_eq]; decide
  obtain ⟨_, h, _⟩ := dvr_adjoinRoot_eisenstein hq.monic hd
    (TauCeti.isEisensteinAt_X_pow_add_C_mul_X_add_C_of_irreducible ha hc (by decide))
  exact ⟨inferInstance, h⟩

/-- If w is a uniformizer, then w - w³ is another uniformizer. -/
private theorem irreducible_sub_cube {w : V} (hw : Irreducible w) :
    Irreducible (w - w ^ 3) := by
  have hwM : w ∈ maximalIdeal V := (mem_maximalIdeal _).mpr hw.not_isUnit
  have hu : IsUnit (1 - w ^ 2) := notMem_maximalIdeal.mp fun h ↦
    (maximalIdeal.isMaximal V).ne_top <| (Ideal.eq_top_iff_one _).mpr <| by
      simpa using (maximalIdeal V).add_mem h ((maximalIdeal V).pow_mem_of_mem hwM 2 (by decide))
  have h : w - w ^ 3 = w * (1 - w ^ 2) := by ring
  rw [h]
  exact (irreducible_mul_isUnit hu).mpr hw

/-- Odd-characteristic quadratic at infinity on the ramified slope branch. -/
theorem dvr_adjoinRoot_infinity_odd {w : V} (hw : Irreducible w) :
    ∃ _ : IsDomain (AdjoinRoot (X ^ 2 - C (w - w ^ 3))),
      IsDiscreteValuationRing (AdjoinRoot (X ^ 2 - C (w - w ^ 3))) := by
  obtain ⟨_, h, _⟩ := dvr_adjoinRoot_slope (irreducible_sub_cube hw) (n := 2) (by decide)
  exact ⟨inferInstance, h⟩

/-- The other quadratic at infinity is Eisenstein even when two is in the maximal ideal. -/
theorem dvr_adjoinRoot_infinity_even {w : V} (hw : Irreducible w) :
    ∃ _ : IsDomain (AdjoinRoot (X ^ 2 + C (w ^ 2) * X - C w)),
      IsDiscreteValuationRing (AdjoinRoot (X ^ 2 + C (w ^ 2) * X - C w)) := by
  rw [sub_eq_add_neg, ← C_neg]
  exact dvr_adjoinRoot_quadratic
    ((maximalIdeal V).pow_mem_of_mem ((mem_maximalIdeal _).mpr hw.not_isUnit) 2 (by decide))
    (irreducible_neg_of_irreducible hw)

/-- Odd-characteristic quadratic at the origin on the ramified slope branch. -/
theorem dvr_adjoinRoot_origin_odd {x : V} (hx : Irreducible x) :
    ∃ _ : IsDomain (AdjoinRoot (X ^ 2 - C (x ^ 3 - x))),
      IsDiscreteValuationRing (AdjoinRoot (X ^ 2 - C (x ^ 3 - x))) := by
  have h : x ^ 3 - x = -(x - x ^ 3) := by ring
  rw [h]
  obtain ⟨_, hd, _⟩ := dvr_adjoinRoot_slope
    (irreducible_neg_of_irreducible (irreducible_sub_cube hx)) (n := 2) (by decide)
  exact ⟨inferInstance, hd⟩

/-- A monic quadratic with unit discriminant gives an étale algebra. -/
theorem etale_adjoinRoot_quadratic {R : Type*} [CommRing R] [Nontrivial R] {a c : R}
    (h : IsUnit (a ^ 2 - 4 * c)) : Algebra.Etale R (AdjoinRoot (X ^ 2 + C a * X + C c)) := by
  apply ((isMonicOfDegree_add_add_two a c).monic).etale_adjoinRoot_iff.mpr
  simpa using (separable_quadratic_of_isUnit_discrim
    (a := (1 : R)) (b := a) (c := c) (by simpa [discrim] using h))

/-- The quadratic at the origin with linear coefficient one is étale when the slope root
is in the maximal ideal. -/
theorem etale_adjoinRoot_origin_even {x : V} (hx : x ∈ maximalIdeal V) :
    Algebra.Etale V (AdjoinRoot (X ^ 2 + X - C (x ^ 3))) := by
  have h : (1 : V) ^ 2 - 4 * -(x ^ 3) = 1 + 4 * x ^ 3 := by ring
  have hu : IsUnit ((1 : V) + 4 * x ^ 3) := notMem_maximalIdeal.mp fun hsum ↦
    (maximalIdeal.isMaximal V).ne_top <| (Ideal.eq_top_iff_one _).mpr <| by
      simpa using (maximalIdeal V).sub_mem hsum ((maximalIdeal V).mul_mem_left 4
        ((maximalIdeal V).pow_mem_of_mem hx 3 (by decide)))
  have he := etale_adjoinRoot_quadratic (a := 1) (c := -(x ^ 3)) (h.symm ▸ hu)
  rw [C_1, one_mul, C_neg, ← sub_eq_add_neg] at he
  exact he

/-- The change of variable y = 2z + 1 in the even model, when two is a unit. -/
noncomputable def adjoinRoot_completeSquare {R : Type*} [CommRing R] (c : R)
    (h2 : IsUnit (2 : R)) :
    AdjoinRoot (X ^ 2 + X - C c) ≃ₐ[R] AdjoinRoot (X ^ 2 - C (1 + 4 * c)) := by
  let f : R[X] := X ^ 2 + X - C c
  let g : R[X] := X ^ 2 - C (1 + 4 * c)
  let r : R := ↑(h2.unit⁻¹)
  have hr : r * 2 = 1 := h2.val_inv_mul
  have hf : AdjoinRoot.root f ^ 2 + AdjoinRoot.root f = algebraMap R (AdjoinRoot f) c := by
    have h : aeval (AdjoinRoot.root f) f = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    change aeval (AdjoinRoot.root f) (X ^ 2 + X - C c) = 0 at h
    simpa only [map_sub, map_pow, map_add, aeval_X, aeval_C, sub_eq_zero] using h
  have hg : AdjoinRoot.root g ^ 2 = 1 + 4 * algebraMap R (AdjoinRoot g) c := by
    have h : aeval (AdjoinRoot.root g) g = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    change aeval (AdjoinRoot.root g) (X ^ 2 - C (1 + 4 * c)) = 0 at h
    rw [map_sub, map_pow, aeval_X, aeval_C, map_add, map_one, map_mul, map_ofNat,
      sub_eq_zero] at h
    exact h
  have hrf : algebraMap R (AdjoinRoot f) r * 2 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg (algebraMap R (AdjoinRoot f)) hr
  have hrg : algebraMap R (AdjoinRoot g) r * 2 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using congrArg (algebraMap R (AdjoinRoot g)) hr
  let y := algebraMap R (AdjoinRoot g) r * (AdjoinRoot.root g - 1)
  let z := 2 * AdjoinRoot.root f + 1
  have hy : aeval y f = 0 := by
    change aeval y (X ^ 2 + X - C c) = 0
    rw [map_sub, map_add, map_pow, aeval_X, aeval_C]
    change (algebraMap R (AdjoinRoot g) r * (AdjoinRoot.root g - 1)) ^ 2 +
      algebraMap R (AdjoinRoot g) r * (AdjoinRoot.root g - 1) -
      algebraMap R (AdjoinRoot g) c = 0
    linear_combination (algebraMap R (AdjoinRoot g) r) ^ 2 * hg +
      ((2 * algebraMap R (AdjoinRoot g) r + 1) * algebraMap R (AdjoinRoot g) c -
        algebraMap R (AdjoinRoot g) r * (AdjoinRoot.root g - 1)) * hrg
  have hz : aeval z g = 0 := by
    change aeval z (X ^ 2 - C (1 + 4 * c)) = 0
    rw [map_sub, map_pow, aeval_X, aeval_C, map_add, map_one, map_mul, map_ofNat]
    change (2 * AdjoinRoot.root f + 1) ^ 2 - (1 + 4 * algebraMap R (AdjoinRoot f) c) = 0
    linear_combination 4 * hf
  let forward := AdjoinRoot.liftAlgHom f (Algebra.ofId R (AdjoinRoot g)) y hy
  let backward := AdjoinRoot.liftAlgHom g (Algebra.ofId R (AdjoinRoot f)) z hz
  have hforward : forward (AdjoinRoot.root f) = y := AdjoinRoot.liftAlgHom_root f _ _ _
  have hbackward : backward (AdjoinRoot.root g) = z := AdjoinRoot.liftAlgHom_root g _ _ _
  refine AlgEquiv.ofAlgHom forward backward (AdjoinRoot.algHom_ext ?_) (AdjoinRoot.algHom_ext ?_)
  · change forward (backward (AdjoinRoot.root g)) = AdjoinRoot.root g
    rw [hbackward]
    change forward (2 * AdjoinRoot.root f + 1) = AdjoinRoot.root g
    rw [map_add, map_mul, map_ofNat, map_one, hforward]
    change 2 * (algebraMap R (AdjoinRoot g) r * (AdjoinRoot.root g - 1)) + 1 = AdjoinRoot.root g
    linear_combination (AdjoinRoot.root g - 1) * hrg
  · change backward (forward (AdjoinRoot.root f)) = AdjoinRoot.root f
    rw [hforward]
    change backward (algebraMap R (AdjoinRoot g) r * (AdjoinRoot.root g - 1)) = AdjoinRoot.root f
    rw [map_mul, backward.commutes, map_sub, hbackward, map_one]
    change algebraMap R (AdjoinRoot f) r * (2 * AdjoinRoot.root f + 1 - 1) = AdjoinRoot.root f
    linear_combination AdjoinRoot.root f * hrf

/-- If the even model's discriminant is a uniformizer then the branch is a DVR.
In this case two must already be a unit. -/
theorem dvr_adjoinRoot_origin_even {c : V} (hc : Irreducible (1 + 4 * c)) :
    ∃ _ : IsDomain (AdjoinRoot (X ^ 2 + X - C c)),
      IsDiscreteValuationRing (AdjoinRoot (X ^ 2 + X - C c)) := by
  have h2 : IsUnit (2 : V) := notMem_maximalIdeal.mp fun h ↦ by
    have h4 : 4 * c ∈ maximalIdeal V := by
      convert (maximalIdeal V).mul_mem_left (2 * c) h using 1
      ring
    exact (maximalIdeal.isMaximal V).ne_top <| (Ideal.eq_top_iff_one _).mpr <| by
      simpa using (maximalIdeal V).sub_mem ((mem_maximalIdeal _).mpr hc.not_isUnit) h4
  let e := adjoinRoot_completeSquare c h2
  obtain ⟨_, _, _⟩ := dvr_adjoinRoot_slope hc (n := 2) (by decide)
  have := e.toMulEquiv.isDomain _
  exact ⟨inferInstance, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm.toRingEquiv⟩

/-- A unit slope and invertible degree give an étale root algebra. -/
theorem etale_adjoinRoot_slope {R : Type*} [CommRing R] {a : R} {n : ℕ}
    (hn : 0 < n) (hn' : IsUnit (n : R)) (ha : IsUnit a) :
    Algebra.Etale R (AdjoinRoot (X ^ n - C a)) :=
  (monic_X_pow_sub_C _ (Nat.ne_of_gt hn)).etale_adjoinRoot_iff.mpr
    (by simpa using separable_X_pow_sub_C_unit ha.unit hn')

/-- The maximal localizations of a finite étale algebra over a DVR are DVRs.
The base uniformizers remain uniformizers at each of these localizations. -/
theorem dvr_localization_of_finite_etale {S : Type*} [CommRing S] [Algebra V S]
    [Module.Finite V S] [Algebra.Etale V S] (p : Ideal S) [p.IsMaximal] :
    ∃ _ : IsDomain (Localization.AtPrime p),
      IsDiscreteValuationRing (Localization.AtPrime p) ∧
        ∀ a : V, Irreducible a → Irreducible (algebraMap V (Localization.AtPrime p) a) := by
  have hp : p.comap (algebraMap V S) = maximalIdeal V :=
    Ideal.comap_eq_maximalIdeal_of_isIntegral p
  obtain ⟨g, _, hloc, hdom, hdvr, _, ha⟩ :=
    TauCeti.IsDiscreteValuationRing.exists_notMem_isLocalization_atPrime_away_of_etale p hp
  let e := IsLocalization.algEquiv p.primeCompl (Localization.Away g) (Localization.AtPrime p)
  have := e.symm.toMulEquiv.isDomain (Localization.Away g)
  refine ⟨inferInstance,
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.toRingEquiv, fun a ha' ↦ ?_⟩
  have hmap : e (algebraMap V (Localization.Away g) a) =
      algebraMap V (Localization.AtPrime p) a := by
    rw [IsScalarTower.algebraMap_apply V S (Localization.Away g),
      IsScalarTower.algebraMap_apply V S (Localization.AtPrime p), AlgEquiv.commutes]
  rw [← hmap]
  exact (ha _ ha').map e.toMulEquiv

private theorem unit_or_irreducible_of_dvd {R : Type*} [CommRing R] {a b : R}
    (hd : a ∣ b) (hb : IsUnit b ∨ Irreducible b) : IsUnit a ∨ Irreducible a := by
  rcases hb with hu | hi
  · exact Or.inl (isUnit_of_dvd_unit hd hu)
  obtain ⟨c, rfl⟩ := hd
  rcases irreducible_mul_iff.mp hi with h | h
  · exact Or.inr h.1
  · exact Or.inl h.2

/-- On a unit-slope branch with two invertible, the odd model's quadratic parameter is
a unit or a uniformizer if both slope boundary values have that property. -/
theorem unit_or_irreducible_odd_branch {x : V} {n : ℕ} (hn : Odd n)
    (hx : IsUnit x) (h2 : IsUnit (2 : V))
    (hm : IsUnit (x ^ n - 1) ∨ Irreducible (x ^ n - 1))
    (hp : IsUnit (x ^ n + 1) ∨ Irreducible (x ^ n + 1)) :
    IsUnit (x ^ 3 - x) ∨ Irreducible (x ^ 3 - x) := by
  have hm' := unit_or_irreducible_of_dvd (by simpa using sub_dvd_pow_sub_pow x 1 n) hm
  have hp' := unit_or_irreducible_of_dvd (by simpa using hn.add_dvd_pow_add_pow x 1) hp
  have hnot : ¬ (Irreducible (x - 1) ∧ Irreducible (x + 1)) := by
    rintro ⟨hm'', hp''⟩
    have h := (maximalIdeal V).sub_mem
      ((mem_maximalIdeal _).mpr hp''.not_isUnit) ((mem_maximalIdeal _).mpr hm''.not_isUnit)
    exact (notMem_maximalIdeal.mpr h2) (by convert h using 1; ring)
  have heq : x ^ 3 - x = x * ((x - 1) * (x + 1)) := by ring
  rw [heq]
  rcases hm' with hm' | hm'
  · exact hp'.imp (fun hu ↦ hx.mul (hm'.mul hu)) fun hi ↦
      (irreducible_isUnit_mul hx).mpr ((irreducible_isUnit_mul hm').mpr hi)
  · have hp' := hp'.resolve_right (fun hi ↦ hnot ⟨hm', hi⟩)
    exact Or.inr ((irreducible_isUnit_mul hx).mpr ((irreducible_mul_isUnit hp').mpr hm'))

/-- The even model's discriminant divides the slope expression for every odd degree.
This gives the local order bound directly in each branch. -/
theorem unit_or_irreducible_even_branch {R : Type*} [CommRing R] {x u : R} {n : ℕ}
    (hn : Odd n) (hx : x ^ n = u)
    (hd : IsUnit (1 + 4 ^ n * u ^ 3) ∨ Irreducible (1 + 4 ^ n * u ^ 3)) :
    IsUnit (1 + 4 * x ^ 3) ∨ Irreducible (1 + 4 * x ^ 3) := by
  apply unit_or_irreducible_of_dvd _ hd
  have h := hn.add_dvd_pow_add_pow (1 : R) (4 * x ^ 3)
  rw [one_pow, mul_pow, ← pow_mul, Nat.mul_comm 3 n, pow_mul, hx] at h
  exact h

/-- The odd quadratic has normal local rings if its parameter is a unit or a uniformizer
and two is invertible. -/
theorem normal_localizations_odd_quadratic {c : V} (h2 : IsUnit (2 : V))
    (hc : IsUnit c ∨ Irreducible c) (q : Ideal (AdjoinRoot (X ^ 2 - C c))) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  rcases hc with hu | hi
  · have := etale_adjoinRoot_slope (n := 2) (by decide) (by simpa only [Nat.cast_ofNat] using h2) hu
    exact ⟨TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_isIntegrallyClosed V q,
      TauCeti.Algebra.Etale.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed V q⟩
  · obtain ⟨_, _, _⟩ := dvr_adjoinRoot_slope hi (n := 2) (by decide)
    exact ⟨inferInstance, inferInstance⟩

/-- The even quadratic has normal local rings if its discriminant is a unit or a uniformizer. -/
theorem normal_localizations_even_quadratic {c : V} (hc : IsUnit (1 + 4 * c) ∨
    Irreducible (1 + 4 * c)) (q : Ideal (AdjoinRoot (X ^ 2 + X - C c))) [q.IsPrime] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  rcases hc with hu | hi
  · have h : IsUnit ((1 : V) ^ 2 - 4 * -c) := by
      convert hu using 1
      ring
    have he := etale_adjoinRoot_quadratic (a := 1) (c := -c) h
    rw [C_1, one_mul, C_neg, ← sub_eq_add_neg] at he
    exact ⟨TauCeti.Algebra.Etale.isDomain_localization_atPrime_of_isIntegrallyClosed V q,
      TauCeti.Algebra.Etale.isIntegrallyClosed_localization_atPrime_of_isIntegrallyClosed V q⟩
  · obtain ⟨_, _⟩ := dvr_adjoinRoot_origin_even hi
    exact ⟨inferInstance, inferInstance⟩

/-- The maximal local rings of a monic root algebra can be tested after localizing the
coefficient ring at the corresponding maximal ideals. -/
theorem normal_localization_adjoinRoot_of_base {R : Type*} [CommRing R] {f : R[X]}
    (hf : f.Monic)
    (h : ∀ (p : Ideal R) [p.IsMaximal],
      ∀ (q : Ideal (AdjoinRoot (f.map (algebraMap R (Localization.AtPrime p))))) [q.IsPrime],
        IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q))
    (q : Ideal (AdjoinRoot f)) [q.IsMaximal] :
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let S := AdjoinRoot f
  have : Module.Finite R S := hf.finite_adjoinRoot
  let p := q.under R
  have : p.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal q
  let U := Localization.AtPrime p
  let B := U ⊗[R] S
  let M := Algebra.algebraMapSubmonoid S p.primeCompl
  let : Algebra S B := Algebra.TensorProduct.rightAlgebra
  have : IsLocalization M B := IsLocalization.tensorRight U p.primeCompl
  have hdis : Disjoint (M : Set S) q := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨r, hr, rfl⟩ hq
    exact hr hq
  let Q := q.map (algebraMap S B)
  have : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M B q inferInstance hdis
  let e := AdjoinRoot.algebraTensorAlgEquiv U f
  obtain ⟨_, _⟩ := e.symm.toRingEquiv.forall_isDomain_and_isIntegrallyClosed (h p) Q
  have hQ : Q.under S = q :=
    IsLocalization.under_map_of_isPrime_disjoint M B inferInstance hdis
  have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M
    (Localization.AtPrime Q) Q
  have hM : (Q.under S).primeCompl = q.primeCompl := by
    ext x
    change x ∉ Q.under S ↔ x ∉ q
    rw [hQ]
  have : IsLocalization q.primeCompl (Localization.AtPrime Q) := hM ▸ this
  let e' := IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (Localization.AtPrime Q)
  exact ⟨e'.toMulEquiv.isDomain _,
    IsIntegrallyClosed.of_equiv (R := Localization.AtPrime Q) e'.symm.toRingEquiv⟩

private theorem slope_root_pow {R : Type*} [CommRing R] {a : R} (n : ℕ) :
    AdjoinRoot.root (X ^ n - C a) ^ n = algebraMap R (AdjoinRoot (X ^ n - C a)) a := by
  let f : R[X] := X ^ n - C a
  have h : aeval (AdjoinRoot.root f) f = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  change aeval (AdjoinRoot.root f) (X ^ n - C a) = 0 at h
  simpa only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using h

/-- At a unit slope, the odd section model is normal at each maximal ideal if two is
invertible and both boundary values are units or uniformizers. -/
theorem normal_localizations_unit_slope_odd {u : V} {n : ℕ} (hn : Odd n)
    (hn' : IsUnit (n : V)) (hu : IsUnit u) (h2 : IsUnit (2 : V))
    (hm : IsUnit (u - 1) ∨ Irreducible (u - 1))
    (hp : IsUnit (u + 1) ∨ Irreducible (u + 1)) :
    let S := AdjoinRoot (X ^ n - C u)
    let x := AdjoinRoot.root (X ^ n - C u)
    ∀ (q : Ideal (AdjoinRoot (X ^ 2 - C (x ^ 3 - x) : S[X]))) [q.IsMaximal],
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let S := AdjoinRoot (X ^ n - C u)
  let x := AdjoinRoot.root (X ^ n - C u)
  have hn0 := hn.pos
  have : Module.Finite V S := (monic_X_pow_sub_C u hn0.ne').finite_adjoinRoot
  have : Algebra.Etale V S := etale_adjoinRoot_slope hn0 hn' hu
  change ∀ (q : Ideal (AdjoinRoot (X ^ 2 - C (x ^ 3 - x) : S[X]))) [q.IsMaximal],
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q)
  intro q hq
  apply normal_localization_adjoinRoot_of_base (monic_X_pow_sub_C (x ^ 3 - x) (n := 2) (by decide)) _ q
  intro p hp' Q hQ
  let U := Localization.AtPrime p
  let i := algebraMap S U
  let j := algebraMap V U
  obtain ⟨_, _, hi⟩ := dvr_localization_of_finite_etale (V := V) p
  have hx : i x ^ n = j u := by
    rw [← map_pow, slope_root_pow, IsScalarTower.algebraMap_apply V S U]
  have hxu : IsUnit (i x) := (isUnit_pow_iff hn0.ne').mp (hx.symm ▸ hu.map j)
  have htwo : IsUnit (2 : U) := by simpa only [map_ofNat] using h2.map j
  have hm' : IsUnit (i x ^ n - 1) ∨ Irreducible (i x ^ n - 1) := by
    rw [hx, ← map_one j, ← map_sub]
    exact hm.imp (fun h ↦ h.map j) (hi _)
  have hp'' : IsUnit (i x ^ n + 1) ∨ Irreducible (i x ^ n + 1) := by
    rw [hx, ← map_one j, ← map_add]
    exact hp.imp (fun h ↦ h.map j) (hi _)
  have heq : (X ^ 2 - C (i x ^ 3 - i x) : U[X]) =
      (X ^ 2 - C (x ^ 3 - x) : S[X]).map i := by
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      map_sub, map_pow]
  exact (AdjoinRoot.algEquivOfEq U _ _ heq).toRingEquiv.forall_isDomain_and_isIntegrallyClosed
    (normal_localizations_odd_quadratic htwo (unit_or_irreducible_odd_branch hn hxu htwo hm' hp'')) Q

/-- At a unit slope, the even section model is normal at each maximal ideal if the slope
expression controlling its discriminant is a unit or a uniformizer. -/
theorem normal_localizations_unit_slope_even {u : V} {n : ℕ} (hn : Odd n)
    (hn' : IsUnit (n : V)) (hu : IsUnit u)
    (hd : IsUnit (1 + 4 ^ n * u ^ 3) ∨ Irreducible (1 + 4 ^ n * u ^ 3)) :
    let S := AdjoinRoot (X ^ n - C u)
    let x := AdjoinRoot.root (X ^ n - C u)
    ∀ (q : Ideal (AdjoinRoot (X ^ 2 + X - C (x ^ 3) : S[X]))) [q.IsMaximal],
      IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q) := by
  let S := AdjoinRoot (X ^ n - C u)
  let x := AdjoinRoot.root (X ^ n - C u)
  have hn0 := hn.pos
  have : Module.Finite V S := (monic_X_pow_sub_C u hn0.ne').finite_adjoinRoot
  have : Algebra.Etale V S := etale_adjoinRoot_slope hn0 hn' hu
  change ∀ (q : Ideal (AdjoinRoot (X ^ 2 + X - C (x ^ 3) : S[X]))) [q.IsMaximal],
    IsDomain (Localization.AtPrime q) ∧ IsIntegrallyClosed (Localization.AtPrime q)
  intro q hq
  have hqmonic : (X ^ 2 + X - C (x ^ 3) : S[X]).Monic := by
    have := AdjoinRoot.nontrivial (f := X ^ n - C u) (by rw [degree_X_pow_sub_C hn0]; exact_mod_cast hn0.ne')
    simpa only [C_1, one_mul, C_neg, ← sub_eq_add_neg] using
      (isMonicOfDegree_add_add_two (1 : S) (-(x ^ 3))).monic
  apply normal_localization_adjoinRoot_of_base hqmonic _ q
  intro p hp Q hQ
  let U := Localization.AtPrime p
  let i := algebraMap S U
  let j := algebraMap V U
  obtain ⟨_, _, hi⟩ := dvr_localization_of_finite_etale (V := V) p
  have hx : i x ^ n = j u := by
    rw [← map_pow, slope_root_pow, IsScalarTower.algebraMap_apply V S U]
  have hd' : IsUnit (1 + 4 ^ n * (j u) ^ 3) ∨ Irreducible (1 + 4 ^ n * (j u) ^ 3) := by
    simpa only [map_add, map_one, map_mul, map_pow, map_ofNat] using
      hd.imp (fun h ↦ h.map j) (hi _)
  have heq : (X ^ 2 + X - C (i x ^ 3) : U[X]) = (X ^ 2 + X - C (x ^ 3) : S[X]).map i := by
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, map_pow]
  exact (AdjoinRoot.algEquivOfEq U _ _ heq).toRingEquiv.forall_isDomain_and_isIntegrallyClosed
    (normal_localizations_even_quadratic (unit_or_irreducible_even_branch hn hx hd')) Q

/-- A ring whose maximal localizations are integrally closed domains is integrally closed
in every localization at nonzerodivisors. -/
theorem isIntegrallyClosedIn_of_normal_maximal_localizations
    {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]
    (M : Submonoid R) [IsLocalization M E] (hM : M ≤ R⁰)
    (h : ∀ (p : Ideal R) [p.IsMaximal],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) :
    IsIntegrallyClosedIn R E := by
  refine ⟨IsLocalization.injective E hM, fun {x} ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq M x
    have ha : a ∈ Ideal.span {(s : R)} := by
      apply Ideal.mem_of_localization_maximal
      intro p hp
      let U := Localization.AtPrime p
      let F := FractionRing U
      obtain ⟨_, _⟩ := h p
      let i := algebraMap R U
      let j := algebraMap U F
      have hunit (v : M) : IsUnit (Algebra.ofId R F v) := by
        rw [Algebra.ofId_apply, IsScalarTower.algebraMap_apply R U F]
        exact IsLocalization.map_units F
          (⟨i v, IsLocalization.nonZeroDivisors_le_comap p.primeCompl U (hM v.property)⟩ : U⁰)
      let l : E →ₐ[R] F := IsLocalization.liftAlgHom hunit
      have hx' : IsIntegral U (l (IsLocalization.mk' E a s)) := (hx.map l).tower_top
      obtain ⟨b, hb⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hx'
      have hrel := congrArg l (IsLocalization.mk'_spec E a s)
      change l (IsLocalization.mk' E a s * algebraMap R E s) = l (algebraMap R E a) at hrel
      rw [map_mul, l.commutes, l.commutes, ← hb,
        IsScalarTower.algebraMap_apply R U F, IsScalarTower.algebraMap_apply R U F,
        ← map_mul] at hrel
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
      exact ⟨b, by rw [mul_comm]; exact (IsFractionRing.injective U F hrel).symm⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ha
    exact ⟨c, IsLocalization.eq_mk'_of_mul_eq (by rw [mul_comm, hc])⟩
  · rintro ⟨y, rfl⟩
    exact isIntegral_algebraMap

/-- An integral torsion-free order with normal maximal localizations is the integral closure
of its base in its generic fibre. -/
theorem isIntegralClosure_genericFiber_of_normal_maximal_localizations
    {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [Module.IsTorsionFree R S] [Algebra.IsIntegral R S]
    (h : ∀ (p : Ideal S) [p.IsMaximal],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) :
    IsIntegralClosure S R (S ⊗[R] FractionRing R) := by
  let M := Algebra.algebraMapSubmonoid S R⁰
  have hM : M ≤ S⁰ := by
    rintro _ ⟨r, hr, rfl⟩
    refine mem_nonZeroDivisors_iff_left.mpr fun s hs ↦ ?_
    exact (smul_eq_zero_iff_right (mem_nonZeroDivisors_iff_ne_zero.mp hr)).mp
      (by rwa [Algebra.smul_def])
  have : IsIntegrallyClosedIn S (S ⊗[R] FractionRing R) :=
    isIntegrallyClosedIn_of_normal_maximal_localizations M hM h
  exact IsIntegralClosure.of_isIntegrallyClosedIn

end DartLean.J2JapaneseSection

end
