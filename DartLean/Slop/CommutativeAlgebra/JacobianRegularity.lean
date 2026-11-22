module

public import DartLean.Slop.CommutativeAlgebra.RegularityDerivations
public import DartLean.Slop.CommutativeAlgebra.DerivationExtension
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section

universe u v w

open IsLocalRing

namespace DartLean

attribute [local instance 2000] Ring.toIntAlgebra

/-! # The Jacobian criterion for regularity, in `c` variables

`DartLean/Slop/CommutativeAlgebra/RegularityDerivations.lean` proves Stacks
[07PF](https://stacks.math.columbia.edu/tag/07PF) — the *hypersurface* Jacobian criterion: if `R`
is regular and some derivation `D` makes `D f` a unit modulo `f`, then `R ⧸ (f)` is regular.

This file proves the version with `c` equations and `c` derivations, which is what the
smoothness ⟹ regularity implication (Stacks Algebra Lemma 10.163.10 = [07NF]) needs:

> Let `P` be a regular ring, `y : σ → P` a finite family, `D : σ → Derivation ℤ P P`.  If the
> `σ × σ` matrix `(D j (y i))` has determinant a unit of `P ⧸ (y)`, then `P ⧸ (y)` is regular.

The proof is the classical one and needs no new dimension theory: at a prime `Q ⊇ (y)` the
matrix is invertible over the residue field, and applying `D j` to a relation
`∑ aᵢ yᵢ ∈ 𝔪_Q ^ 2` (using `Derivation.apply_mem_of_mem_sq`) shows that the images of the `yᵢ` in the
cotangent space `𝔪_Q ⧸ 𝔪_Q ^ 2` are linearly independent.  Vendored PR #28683's
`quotient_isRegularLocalRing_tfae` then says exactly that the quotient by such a family is
regular local.

Main results:

* `linearIndependent_toCotangent_of_derivations` — the linear independence statement;
* `isRegularLocalRing_quotient_of_derivations` — the local form;
* `isRegularRing_quotient_of_derivations` — the global form (Jacobian criterion proper).
-/

section LinearIndependence

variable {A : Type u} [CommRing A] [IsLocalRing A] {σ : Type w} [Fintype σ] [DecidableEq σ]

/-- **The Jacobian criterion, cotangent form.**  If `y : σ → 𝔪_A` and `D : σ → Derivation ℤ A A`
are such that the matrix `(D j (y i))` is invertible over the residue field, then the images of
the `y i` in the cotangent space `𝔪_A ⧸ 𝔪_A ^ 2` are linearly independent. -/
theorem linearIndependent_toCotangent_of_derivations
    (y : σ → A) (hy : ∀ i, y i ∈ maximalIdeal A) (D : σ → Derivation ℤ A A)
    (hdet : (Matrix.of fun i j ↦ residue A (D j (y i))).det ≠ 0) :
    LinearIndependent (ResidueField A) fun i : σ ↦ (maximalIdeal A).toCotangent ⟨y i, hy i⟩ := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  choose a ha using fun i ↦ IsLocalRing.residue_surjective (R := A) (g i)
  -- Rewrite the relation with lifted coefficients.
  have key : (maximalIdeal A).toCotangent (∑ i, a i • (⟨y i, hy i⟩ : maximalIdeal A)) = 0 := by
    rw [map_sum]
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, ← ha i]
    exact (IsScalarTower.algebraMap_smul (ResidueField A) (a i)
      ((maximalIdeal A).toCotangent ⟨y i, hy i⟩)).symm
  have hmem : (∑ i, a i * y i) ∈ (maximalIdeal A) ^ 2 := by
    have h := (Ideal.toCotangent_eq_zero _ _).mp key
    simpa using h
  -- Apply each derivation.
  have hD : ∀ j, (∑ i, a i * D j (y i)) ∈ maximalIdeal A := by
    intro j
    have h1 : (D j) (∑ i, a i * y i) ∈ maximalIdeal A := (D j).apply_mem_of_mem_sq hmem
    rw [map_sum] at h1
    have h2 : ∀ i : σ, (D j) (a i * y i) = a i * D j (y i) + y i * D j (a i) := by
      intro i
      rw [Derivation.leibniz]
      simp [smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ h2 i, Finset.sum_add_distrib] at h1
    have h3 : (∑ i, y i * D j (a i)) ∈ maximalIdeal A :=
      Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (hy i)
    simpa using Ideal.sub_mem _ h1 h3
  -- Conclude with invertibility of the matrix over the residue field.
  have hvec : Matrix.vecMul g (Matrix.of fun i j ↦ residue A (D j (y i))) = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have : ∀ i : σ, g i * residue A (D j (y i)) = residue A (a i * D j (y i)) := by
      intro i
      rw [map_mul, ha i]
    rw [Finset.sum_congr rfl fun i _ ↦ this i, ← map_sum]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr (hD j)
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet hvec) i

end LinearIndependence

section LocalCriterion

variable {A : Type u} [CommRing A] {σ : Type w} [Fintype σ] [DecidableEq σ]

/-- **The Jacobian criterion for regularity, local form.**  Let `A` be a regular local ring,
`y : σ → 𝔪_A` a finite family and `D : σ → Derivation ℤ A A` a family of derivations whose
Jacobian matrix `(D j (y i))` is invertible over the residue field.  Then `A ⧸ (y)` is a regular
local ring. -/
theorem isRegularLocalRing_quotient_of_derivations [IsRegularLocalRing A]
    (y : σ → A) (hy : ∀ i, y i ∈ maximalIdeal A) (D : σ → Derivation ℤ A A)
    (hdet : IsUnit (Matrix.of fun i j ↦ residue A (D j (y i))).det) :
    IsRegularLocalRing (A ⧸ Ideal.span (Set.range y)) := by
  classical
  have hli := linearIndependent_toCotangent_of_derivations y hy D hdet.ne_zero
  have hinj : Function.Injective y := fun i j hij ↦
    hli.injective (congrArg _ (Subtype.ext hij))
  obtain ⟨S, hSset⟩ : ∃ S : Finset A, (S : Set A) = Set.range y :=
    ⟨Finset.image y Finset.univ, by simp⟩
  have sub : (S : Set A) ⊆ maximalIdeal A := by
    rw [hSset]
    rintro _ ⟨i, rfl⟩
    exact hy i
  have hli' : LinearIndependent (ResidueField A)
      ((⇑(maximalIdeal A).toCotangent) ∘ Set.inclusion sub) := by
    let e : σ ≃ (S : Set A) :=
      (Equiv.ofInjective y hinj).trans (Set.equivOfEq hSset.symm)
    refine (linearIndependent_equiv e).mp ?_
    have heq : (⇑(maximalIdeal A).toCotangent ∘ Set.inclusion sub) ∘ ⇑e =
        fun i ↦ (maximalIdeal A).toCotangent ⟨y i, hy i⟩ := by
      funext i
      exact congrArg (maximalIdeal A).toCotangent (Subtype.ext rfl)
    rw [heq]
    exact hli
  have h3 := ((quotient_isRegularLocalRing_tfae A S sub).out 2 3).mp hli'
  have hspan : Ideal.span (S : Set A) = Ideal.span (Set.range y) := by rw [hSset]
  rw [← hspan]
  exact h3.1

end LocalCriterion

section GlobalCriterion

variable {P : Type u} [CommRing P] {σ : Type w} [Fintype σ] [DecidableEq σ]

/-- If `x` becomes a unit in `P ⧸ I` then `x` avoids every prime containing `I`. -/
theorem notMem_of_isUnit_quotient' {I : Ideal P} {x : P}
    (hx : IsUnit ((Ideal.Quotient.mk I) x)) (Q : Ideal P) [Q.IsPrime] (hIQ : I ≤ Q) :
    x ∉ Q := by
  intro hmem
  have h2 := hx.map (Ideal.Quotient.factor hIQ)
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hmem] at h2
  exact not_isUnit_zero h2

/-- **The Jacobian criterion for regularity** (the `c`-equation generalisation of Stacks
[07PF](https://stacks.math.columbia.edu/tag/07PF)).  Let `P` be a regular ring, `y : σ → P` a
finite family of elements, and `D : σ → Derivation ℤ P P` a family of derivations such that the
determinant of the Jacobian matrix `(D j (y i))` is a unit of `P ⧸ (y)`.  Then `P ⧸ (y)` is a
regular ring. -/
theorem isRegularRing_quotient_of_derivations [IsRegularRing P]
    (y : σ → P) (D : σ → Derivation ℤ P P)
    (hdet : IsUnit ((Ideal.Quotient.mk (Ideal.span (Set.range y)))
      (Matrix.of fun i j ↦ D j (y i)).det)) :
    IsRegularRing (P ⧸ Ideal.span (Set.range y)) := by
  classical
  set I : Ideal P := Ideal.span (Set.range y) with hI
  rw [isRegularRing_iff]
  intro Q' hQ'
  have := hQ'
  refine isRegularLocalRing_localization_of_quotient I Q' ?_
  set Q : Ideal P := Q'.comap (Ideal.Quotient.mk I) with hQ
  have hQprime : Q.IsPrime := Ideal.comap_isPrime _ _
  have hIQ : I ≤ Q := by
    intro x hx
    simp only [hQ, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Q'.zero_mem
  set L := Localization.AtPrime Q with hL
  -- the images of `y` in `L`, and the localized derivations
  set f : P →+* L := algebraMap P L with hf
  have hmax := IsLocalization.AtPrime.map_eq_maximalIdeal Q L
  have hyL : ∀ i, f (y i) ∈ maximalIdeal L := by
    intro i
    rw [← hmax]
    exact Ideal.mem_map_of_mem _ (hIQ (Ideal.subset_span ⟨i, rfl⟩))
  set E : σ → Derivation ℤ L L := fun j ↦ derivLocalization (D j) Q.primeCompl L with hE
  have hEapply : ∀ (j : σ) (x : P), E j (f x) = f (D j x) := by
    intro j x
    exact derivLocalization_algebraMap (D j) Q.primeCompl L x
  -- the Jacobian matrix over the residue field of `L`
  have hdetnotmem : (Matrix.of fun i j ↦ D j (y i)).det ∉ Q :=
    notMem_of_isUnit_quotient' hdet Q hIQ
  set φ : P →+* ResidueField L := (residue L).comp f with hφ
  have hdetL : IsUnit (Matrix.of fun i j ↦ residue L (E j (f (y i)))).det := by
    have hmat : (Matrix.of fun i j ↦ residue L (E j (f (y i)))) =
        φ.mapMatrix (Matrix.of fun i j ↦ D j (y i)) := by
      ext i j
      simp [hEapply, hφ]
    rw [hmat, ← RingHom.map_det]
    refine isUnit_iff_ne_zero.mpr ?_
    intro hcon
    refine hdetnotmem ?_
    have : f ((Matrix.of fun i j ↦ D j (y i)).det) ∈ maximalIdeal L :=
      (IsLocalRing.residue_eq_zero_iff _).mp hcon
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L Q _).mp this
  have hyspan : I.map f = Ideal.span (Set.range fun i ↦ f (y i)) := by
    rw [hI, Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hyspan]
  exact isRegularLocalRing_quotient_of_derivations (fun i ↦ f (y i)) hyL E hdetL

end GlobalCriterion

end DartLean
