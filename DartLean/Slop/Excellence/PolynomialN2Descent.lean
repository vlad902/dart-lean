module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

/-!
# N-2 descends from `A[X]` to `A`

`PolyN2Descent.finite_integralClosure_of_polynomial`: if `A` is a domain such that for every finite
extension `L'` of `Frac A[X]` the integral closure of `A[X]` in `L'` is a finite `A[X]`-module,
then the same holds for `A`.

Given a finite extension `L / Frac A`, take `L' = Frac L[X]`.  It is a finite extension of
`Frac A[X]`: it is generated over `Frac A[X]` by the (integral) images of a finite spanning set of
`L / Frac A`.  If `y₁, …, yₙ` generate the integral closure of `A[X]` in `L'`, each `yᵢ` lies in
the integrally closed `L[X]`, and for `b ∈ L` integral over `A`, writing `b = Σ fᵢ yᵢ` and taking
constant coefficients shows `b = Σ fᵢ(0) yᵢ(0)`, with each `yᵢ(0)` integral over `A`.
-/

noncomputable section

namespace DartLean
namespace PolyN2Descent

universe u

open Polynomial

variable {A : Type u} [CommRing A] [IsDomain A]

/-- **N-2 descends along `A → A[X]`** (finite-integral-closure form). -/
theorem finite_integralClosure_of_polynomial
    (h : ∀ (L : Type u) [Field L] [Algebra A[X] L] [Algebra (FractionRing A[X]) L]
      [IsScalarTower A[X] (FractionRing A[X]) L], Module.Finite (FractionRing A[X]) L →
        Module.Finite A[X] (integralClosure A[X] L))
    (L : Type u) [Field L] [Algebra A L] [Algebra (FractionRing A) L]
    [IsScalarTower A (FractionRing A) L] (hfin : Module.Finite (FractionRing A) L) :
    Module.Finite A (integralClosure A L) := by
  classical
  -- the field `L' = Frac L[X]` and its structure maps
  let L' := FractionRing L[X]
  have hinjA : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) L]
    exact (algebraMap (FractionRing A) L).injective.comp (IsFractionRing.injective A _)
  let μ : A[X] →+* L[X] := mapRingHom (algebraMap A L)
  have hμ : Function.Injective μ := Polynomial.map_injective _ hinjA
  let : Algebra A[X] L[X] := μ.toAlgebra
  have : IsScalarTower A[X] L[X] L' := inferInstance
  have hμ' : algebraMap A[X] L' = (algebraMap L[X] L').comp μ :=
    IsScalarTower.algebraMap_eq _ _ _
  have hinj' : Function.Injective (algebraMap A[X] L') := by
    rw [hμ']
    exact (IsFractionRing.injective L[X] L').comp hμ
  have : FaithfulSMul A[X] L' := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj'
  let : Algebra (FractionRing A[X]) L' := FractionRing.liftAlgebra A[X] L'
  let K' := FractionRing A[X]
  let ιL : L →+* L' := (algebraMap L[X] L').comp C
  have hιA : ∀ a : A, ιL (algebraMap A L a) = algebraMap K' L' (algebraMap A[X] K' (C a)) := by
    intro a
    rw [← IsScalarTower.algebraMap_apply]
    rw [hμ']
    simp [μ, ιL]
  -- `ιL (algebraMap (Frac A) L r)` lies in the image of `K'`
  have hιF : ∀ r : FractionRing A, ∃ k : K', ιL (algebraMap (FractionRing A) L r)
      = algebraMap K' L' k := by
    intro r
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) r
    have hb0 : algebraMap A[X] K' (C b) ≠ 0 := by
      rw [Ne, ← map_zero (algebraMap A[X] K'),
        (IsFractionRing.injective A[X] K').eq_iff, C_eq_zero]
      exact nonZeroDivisors.ne_zero hb
    refine ⟨algebraMap A[X] K' (C a) / algebraMap A[X] K' (C b), ?_⟩
    rw [map_div₀, map_div₀, map_div₀, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply, hιA, hιA]
  -- every element of `ιL L` is integral over `K'`
  have hint : ∀ l : L, IsIntegral K' (ιL l) := by
    intro l
    have hl : IsAlgebraic (FractionRing A) l := (Algebra.IsIntegral.isIntegral l).isAlgebraic
    have : Algebra.IsAlgebraic A (FractionRing A) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors A)
    have hlA : IsAlgebraic A l := hl.restrictScalars A
    obtain ⟨a, ha, hai⟩ := hlA.exists_integral_multiple
    have h1 : IsIntegral A[X] (ιL (a • l)) :=
      IsIntegral.map_of_comp_eq (C : A →+* A[X]) ιL
        (RingHom.ext fun x ↦ by
          simp [hμ', μ, ιL]) hai
    have h2 : IsIntegral K' (ιL (a • l)) := h1.tower_top
    have ha' : algebraMap A[X] K' (C a) ≠ 0 := by
      rw [Ne, ← map_zero (algebraMap A[X] K'),
        (IsFractionRing.injective A[X] K').eq_iff, C_eq_zero]
      exact ha
    have hl' : ιL l = algebraMap K' L' (algebraMap A[X] K' (C a))⁻¹ * ιL (a • l) := by
      rw [Algebra.smul_def, map_mul, hιA, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha',
        map_one, one_mul]
    rw [hl']
    exact isIntegral_algebraMap.mul h2
  -- `L'` is a finite extension of `K'`
  obtain ⟨s, hs⟩ := hfin.fg_top
  have hadj : IntermediateField.adjoin K' (ιL '' (s : Set L)) = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    set F := IntermediateField.adjoin K' (ιL '' (s : Set L))
    have hL : ∀ l : L, ιL l ∈ F := by
      intro l
      have hl : l ∈ Submodule.span (FractionRing A) (s : Set L) := hs ▸ Submodule.mem_top
      induction hl using Submodule.span_induction with
      | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
      | zero => rw [map_zero]; exact F.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact F.add_mem hx hy
      | smul r x _ hx =>
        rw [Algebra.smul_def, map_mul]
        obtain ⟨k, hk⟩ := hιF r
        rw [hk]
        exact F.mul_mem (F.algebraMap_mem k) hx
    have hP : ∀ p : L[X], algebraMap L[X] L' p ∈ F := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact F.add_mem hp hq
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
        refine F.mul_mem (hL c) (F.pow_mem ?_ n)
        have : algebraMap L[X] L' X = algebraMap K' L' (algebraMap A[X] K' X) := by
          rw [← IsScalarTower.algebraMap_apply]
          rw [hμ']
          simp [μ]
        rw [this]
        exact F.algebraMap_mem _
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := L[X]) z
    exact F.div_mem (hP p) (hP q)
  have hfin' : Module.Finite K' L' := by
    have : Finite (ιL '' (s : Set L)) := (s.finite_toSet.image _).to_subtype
    have := IntermediateField.finiteDimensional_adjoin (K := K')
      (S := ιL '' (s : Set L)) (by rintro _ ⟨l, -, rfl⟩; exact hint l)
    rw [hadj] at this
    exact Module.Finite.equiv (IntermediateField.topEquiv (F := K') (E := L')).toLinearEquiv
  -- generators of the integral closure of `A[X]` in `L'`
  have hC := h L' hfin'
  obtain ⟨t, ht⟩ := hC.fg_top
  have hy : ∀ c : integralClosure A[X] L', ∃ y : L[X], algebraMap L[X] L' y = c := fun c ↦
    IsIntegrallyClosed.isIntegral_iff.mp (c.property.tower_top (A := L[X]))
  choose y hy using hy
  have hcoeff : (algebraMap A L).comp (constantCoeff : A[X] →+* A)
      = (constantCoeff : L[X] →+* L).comp (algebraMap A[X] L[X]) :=
    RingHom.ext fun p ↦ by
      change algebraMap A L (p.coeff 0) = (p.map (algebraMap A L)).coeff 0
      rw [coeff_map]
  have hyint : ∀ c, IsIntegral A ((y c).coeff 0) := by
    intro c
    have h1 : IsIntegral A[X] (y c) := by
      refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom A[X] L[X] L')
        (IsFractionRing.injective L[X] L')).mp ?_
      change IsIntegral A[X] (algebraMap L[X] L' (y c))
      rw [hy]
      exact c.property
    exact IsIntegral.map_of_comp_eq (constantCoeff : A[X] →+* A)
      (constantCoeff : L[X] →+* L) hcoeff h1
  let g : integralClosure A[X] L' → integralClosure A L := fun c ↦ ⟨(y c).coeff 0, hyint c⟩
  refine ⟨⟨t.image g, eq_top_iff.mpr fun b _ ↦ ?_⟩⟩
  have hbint : IsIntegral A[X] (ιL b) :=
    IsIntegral.map_of_comp_eq (C : A →+* A[X]) ιL
      (RingHom.ext fun x ↦ by
        simp [hμ', μ, ιL]) b.property
  have hmem : (⟨ιL b, hbint⟩ : integralClosure A[X] L') ∈ Submodule.span A[X] (t : Set _) :=
    ht ▸ Submodule.mem_top
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hmem
  have hL'eq : algebraMap L[X] L' (C (b : L))
      = algebraMap L[X] L' (∑ c ∈ t, μ (f c) * y c) := by
    have := congrArg (fun z : integralClosure A[X] L' ↦ (z : L')) hf
    simp only [AddSubmonoidClass.coe_finsetSum, Algebra.smul_def] at this
    change ιL b = _
    rw [← this, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_mul, hy]
    rfl
  have hb := congrArg (fun p : L[X] ↦ p.coeff 0) (IsFractionRing.injective L[X] L' hL'eq)
  simp only [coeff_C_zero, finsetSum_coeff, mul_coeff_zero, μ, coe_mapRingHom, coeff_map] at hb
  have : b = ∑ c ∈ t, (f c).coeff 0 • g c := by
    apply Subtype.ext
    rw [hb, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Subalgebra.coe_smul, Algebra.smul_def]
  rw [this, Finset.coe_image]
  exact Submodule.sum_mem _ fun c hc ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, rfl⟩)

end PolyN2Descent
end DartLean
