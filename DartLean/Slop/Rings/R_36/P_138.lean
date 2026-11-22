module

public import DartLean.Slop.RingProperties.P_138.Def
public import DartLean.Slop.Rings.R_36.Def
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

/-! # `RING_000036` (`ℤ + xℚ[x]`) is not N-2 (`PROP_000138`, lacks)

Let `R = ℤ + xℚ[x]`, embedded in `ℚ[t]` by `x ↦ t²` (`σ`), and let `L = ℚ(t) = Frac ℚ[t]`.
Then `L = K(t)` with `t² = x ∈ R`, where `K = Frac R = ℚ(x)`, so `[L : K] ≤ 2` is finite.
Let `C` be the integral closure of `R` in `L`.

* `C ⊆ ℚ[t]`: an element integral over `R` is integral over `ℚ[t]` (since `R → L` factors through
  `σ`), and `ℚ[t]` is integrally closed.
* For `r ∈ R` and `p ∈ ℚ[t]`, the `t`-coefficient of `σ(r) · p` is `r(0) · p₁`, with `r(0) ∈ ℤ`.
  So if `C` were generated over `R` by `g₁, …, gₙ`, every `t`-coefficient of an element of `C`
  would lie in the `ℤ`-span of the `t`-coefficients of the `gᵢ`.
* But `q t ∈ C` for every `q ∈ ℚ` (as `(qt)² = q² x ∈ R`), so that `ℤ`-span would be all of `ℚ`,
  which is not a finitely generated `ℤ`-module.

Hence `C` is not a finite `R`-module, and `R` is not N-2.  This is the standard failure of
Japaneseness for `D + M` constructions with `D ⊊ Frac D` (here `ℤ ⊊ ℚ`); compare the analogous
argument for `R[X]` in `DartLean/Slop/Rings/R_100245/Def.lean`. -/

noncomputable section

namespace DartLean
namespace R_36

open Polynomial

/-- The embedding `ℤ + xℚ[x] → ℚ[t]`, `x ↦ t²`. -/
def σ : R_36 →+* ℚ[X] := (expand ℚ 2 : ℚ[X] →ₐ[ℚ] ℚ[X]).toRingHom.comp R_36.subtype

theorem σ_apply (r : R_36) : σ r = expand ℚ 2 (r : ℚ[X]) := rfl

theorem σ_injective : Function.Injective σ :=
  (expand_injective two_pos).comp Subtype.val_injective

/-- The field `ℚ(t) = Frac ℚ[t]`. -/
def L : Type := FractionRing ℚ[X]

instance : Field L := inferInstanceAs (Field (FractionRing ℚ[X]))
instance : Algebra ℚ[X] L := inferInstanceAs (Algebra ℚ[X] (FractionRing ℚ[X]))
instance : IsFractionRing ℚ[X] L := inferInstanceAs (IsFractionRing ℚ[X] (FractionRing ℚ[X]))

instance instAlgebraR : Algebra R_36 L := ((algebraMap ℚ[X] L).comp σ).toAlgebra

theorem algebraMap_R (r : R_36) : algebraMap R_36 L r = algebraMap ℚ[X] L (σ r) := rfl

instance : FaithfulSMul R_36 L :=
  (faithfulSMul_iff_algebraMap_injective R_36 L).mpr
    ((IsFractionRing.injective ℚ[X] L).comp σ_injective)

instance : Algebra (FractionRing R_36) L := FractionRing.liftAlgebra R_36 L

instance : IsScalarTower R_36 (FractionRing R_36) L := FractionRing.isScalarTower_liftAlgebra R_36 L

/-- The generator `t` of `L`. -/
def t : L := algebraMap ℚ[X] L X

theorem t_ne_zero : t ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] L)).mpr X_ne_zero

/-- `x ∈ ℤ + xℚ[x]`. -/
def xR : R_36 := ⟨X, by simpa using X_pow_mem_R_36 1⟩

theorem t_sq : t ^ 2 = algebraMap R_36 L xR := by
  rw [algebraMap_R, σ_apply, t, ← map_pow]
  simp [xR]

theorem algebraMap_C_mul_t_sq (q : ℚ) :
    algebraMap ℚ[X] L (C q) * t ^ 2 = algebraMap R_36 L ⟨C q * X, C_mul_X_mem_R_36 q⟩ := by
  rw [algebraMap_R, σ_apply, t, ← map_pow, ← map_mul]
  simp

theorem isIntegral_t : IsIntegral (FractionRing R_36) t := by
  refine IsIntegral.of_pow two_pos ?_
  rw [t_sq, IsScalarTower.algebraMap_apply R_36 (FractionRing R_36) L]
  exact isIntegral_algebraMap

theorem algebraMap_mem_adjoin (p : ℚ[X]) :
    algebraMap ℚ[X] L p ∈ IntermediateField.adjoin (FractionRing R_36) {t} := by
  set F := IntermediateField.adjoin (FractionRing R_36) {t}
  have hR : ∀ r : R_36, algebraMap R_36 L r ∈ F := fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R_36 (FractionRing R_36) L]
    exact IntermediateField.algebraMap_mem _ _
  have ht : t ∈ F := IntermediateField.subset_adjoin _ _ rfl
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n q =>
    have hC : algebraMap ℚ[X] L (C q) ∈ F := by
      have h := algebraMap_C_mul_t_sq q
      rw [← eq_div_iff (pow_ne_zero 2 t_ne_zero)] at h
      rw [h]
      exact div_mem (hR _) (pow_mem ht 2)
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact mul_mem hC (pow_mem ht n)

theorem adjoin_t_eq_top : IntermediateField.adjoin (FractionRing R_36) {t} = ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := ℚ[X]) z
  exact div_mem (algebraMap_mem_adjoin a) (algebraMap_mem_adjoin b)

instance : Module.Finite (FractionRing R_36) L := by
  have h := IntermediateField.adjoin.finiteDimensional isIntegral_t
  rw [adjoin_t_eq_top] at h
  exact Module.Finite.equiv (IntermediateField.topEquiv (F := FractionRing R_36) (E := L)).toLinearEquiv

/-- Elements of `L` integral over `ℤ + xℚ[x]` lie in `ℚ[t]`. -/
theorem exists_of_isIntegral {z : L} (hz : IsIntegral R_36 z) :
    ∃ p : ℚ[X], algebraMap ℚ[X] L p = z := by
  have h : IsIntegral ℚ[X] z := by
    simpa using IsIntegral.map_of_comp_eq σ (RingHom.id L) (by rfl) hz
  exact IsIntegrallyClosed.isIntegral_iff.mp h

/-- The `t`-coefficient of `σ(r) · p` is `r(0) · p₁`. -/
theorem coeff_one_expand_mul (r p : ℚ[X]) :
    (expand ℚ 2 r * p).coeff 1 = r.coeff 0 * p.coeff 1 := by
  rw [coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [coeff_expand]

private theorem not_module_finite_int_rat : ¬ Module.Finite ℤ ℚ := by
  intro h
  have h2 : IsIntegral ℤ ((1 : ℚ) / 2) := (Algebra.IsIntegral.of_finite ℤ ℚ).isIntegral _
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
  have hy' : (y : ℚ) = 1 / 2 := hy
  have h4 : ((2 * y : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; rw [hy']; ring
  have h5 : (2 * y : ℤ) = 1 := by exact_mod_cast h4
  omega

/-- The integral closure of `ℤ + xℚ[x]` in `ℚ(√x)` is not a finite module. -/
theorem not_finite_integralClosure : ¬ Module.Finite R_36 (integralClosure R_36 L) := by
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  have hinj := IsFractionRing.injective ℚ[X] L
  choose P hP using fun g : integralClosure R_36 L ↦ exists_of_isIntegral g.property
  have hPeq : ∀ (g : integralClosure R_36 L) (p : ℚ[X]),
      algebraMap ℚ[X] L p = (g : L) → P g = p := fun g p hp ↦ hinj (by rw [hP, hp])
  let A : Submodule ℤ ℚ := Submodule.span ℤ ((fun g ↦ (P g).coeff 1) '' (s : Set _))
  let N : Submodule R_36 (integralClosure R_36 L) :=
    { carrier := {z | (P z).coeff 1 ∈ A}
      zero_mem' := by
        change (P 0).coeff 1 ∈ A
        rw [hPeq 0 0 (by simp)]
        simp
      add_mem' := by
        intro z w hz hw
        change (P (z + w)).coeff 1 ∈ A
        rw [hPeq (z + w) (P z + P w) (by simp [hP])]
        rw [coeff_add]
        exact add_mem hz hw
      smul_mem' := by
        intro r z hz
        change (P (r • z)).coeff 1 ∈ A
        rw [hPeq (r • z) (σ r * P z)
          (by rw [map_mul, hP, ← algebraMap_R]; rfl)]
        rw [σ_apply, coeff_one_expand_mul]
        obtain ⟨m, hm⟩ := r.property
        rw [hm, ← zsmul_eq_mul]
        exact Submodule.smul_mem _ m hz }
  have hsN : (s : Set _) ⊆ N := fun g hg ↦
    show (P g).coeff 1 ∈ A from Submodule.subset_span ⟨g, hg, rfl⟩
  have htop : (⊤ : Submodule R_36 (integralClosure R_36 L)) ≤ N := by
    rw [← hs]; exact Submodule.span_le.mpr hsN
  have hA : A = ⊤ := by
    refine eq_top_iff.mpr fun q _ ↦ ?_
    have hint : IsIntegral R_36 (algebraMap ℚ[X] L (C q * X)) := by
      refine IsIntegral.of_pow two_pos ?_
      have : algebraMap ℚ[X] L (C q * X) ^ 2 =
          algebraMap R_36 L (⟨C (q ^ 2) * X, C_mul_X_mem_R_36 _⟩ : R_36) := by
        rw [algebraMap_R, σ_apply, ← map_pow]
        congr 1
        simp [mul_pow, C_pow]
      rw [this]
      exact isIntegral_algebraMap
    let z : integralClosure R_36 L := ⟨_, hint⟩
    have hz : z ∈ N := htop Submodule.mem_top
    have : (P z).coeff 1 ∈ A := hz
    rwa [hPeq z (C q * X) rfl, coeff_C_mul_X] at this
  refine not_module_finite_int_rat ⟨⟨s.image fun g ↦ (P g).coeff 1, ?_⟩⟩
  rw [Finset.coe_image]
  exact hA

end R_36

/-- **`RING_000036` (`ℤ + xℚ[x]`) lacks `PROP_000138`** (N-2): the integral closure in the
quadratic extension `ℚ(√x)` of `ℚ(x)` is not a finite module. -/
@[dart_ring_property]
theorem not_P_138_R_36 : ¬ P_138 R_36 := by
  rintro ⟨_, _, h⟩
  exact R_36.not_finite_integralClosure (h R_36.L inferInstance)

end DartLean
