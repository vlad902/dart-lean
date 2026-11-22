module

public import DartLean.Slop.RingProperties.P_138.Def
public import DartLean.Slop.Rings.R_123.Elements
public import DartLean.Slop.Rings.R_123.P_118
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Algebra.CharP.IntermediateField

@[expose] public section

/-! # `RING_000123` is not N-2 (`PROP_000138`)

The argument of `R_36` / `R_158` (`D + M` with `D ⊊ DartLean.V_123/M`), with `ℚ̄ ⊆ ℂ`:

* embed `R ↪ ℂ⟦t⟧` by `X ↦ t²` (`σ`); `L = Frac ℂ⟦t⟧` is generated over `Frac R` by `t`
  (`t² = X ∈ R`, and every `p ∈ ℂ⟦t⟧` is `E(e) + t E(o)` with `E(q) = σ(X q)/t²`),
  so `[L : Frac R] ≤ 2`;
* the integral closure `C` of `R` in `L` lies in `ℂ⟦t⟧` (a DVR, hence integrally closed);
* for `r ∈ R`, `p ∈ ℂ⟦t⟧`, the `t`-coefficient of `σ(r) p` is `r(0) · p₁` with `r(0) ∈ ℚ̄`; so if
  `C` were finite over `R`, the `t`-coefficients of elements of `C` would lie in a finitely
  generated `ℚ̄`-subspace of `ℂ`;
* but `c t ∈ C` for every `c ∈ ℂ` (`(ct)² = c²X ∈ R`), and `ℂ` is not finite over `ℚ̄`
  (it contains the transcendental `cTrans`). -/

noncomputable section

namespace DartLean
namespace R_123

open PowerSeries

/-- `E : X ↦ t²`. -/
abbrev E : DartLean.V_123 →ₐ[ℂ] DartLean.V_123 := PowerSeries.expand 2 two_ne_zero

theorem E_injective : Function.Injective E := fun a b h => by
  ext m
  have := congrArg (coeff (2 * m)) h
  simpa using this

/-- The embedding `R → ℂ⟦t⟧`, `X ↦ t²`. -/
def σ : R_123 →+* DartLean.V_123 := E.toRingHom.comp R_123.subtype

theorem σ_apply (r : R_123) : σ r = E (r : DartLean.V_123) := rfl

theorem σ_injective : Function.Injective σ := E_injective.comp Subtype.val_injective

/-- The field `L = Frac ℂ⟦t⟧`. -/
def L : Type := FractionRing DartLean.V_123

instance : Field L := inferInstanceAs (Field (FractionRing DartLean.V_123))
instance : Algebra DartLean.V_123 L := inferInstanceAs (Algebra DartLean.V_123 (FractionRing DartLean.V_123))
instance : IsFractionRing DartLean.V_123 L := inferInstanceAs (IsFractionRing DartLean.V_123 (FractionRing DartLean.V_123))

instance instAlgebraR : Algebra R_123 L := ((algebraMap DartLean.V_123 L).comp σ).toAlgebra

theorem algebraMap_R (r : R_123) : algebraMap R_123 L r = algebraMap DartLean.V_123 L (σ r) := rfl

instance : FaithfulSMul R_123 L :=
  (faithfulSMul_iff_algebraMap_injective R_123 L).mpr
    ((IsFractionRing.injective DartLean.V_123 L).comp σ_injective)

instance : Algebra (FractionRing R_123) L := FractionRing.liftAlgebra R_123 L

instance : IsScalarTower R_123 (FractionRing R_123) L :=
  FractionRing.isScalarTower_liftAlgebra R_123 L

/-- The generator `t` of `L`. -/
def t : L := algebraMap DartLean.V_123 L X

theorem t_ne_zero : t ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective DartLean.V_123 L)).mpr X_ne_zero

theorem t_sq : t ^ 2 = algebraMap R_123 L x_123 := by
  rw [algebraMap_R, σ_apply, t, ← map_pow]
  simp [x_123]

theorem isIntegral_t : IsIntegral (FractionRing R_123) t := by
  refine IsIntegral.of_pow two_pos ?_
  rw [t_sq, IsScalarTower.algebraMap_apply R_123 (FractionRing R_123) L]
  exact isIntegral_algebraMap

/-- Even/odd decomposition: `p = E(e) + t · E(o)`. -/
theorem eq_even_add_odd (p : DartLean.V_123) :
    p = E (PowerSeries.mk fun n => coeff (2 * n) p) +
      X * E (PowerSeries.mk fun n => coeff (2 * n + 1) p) := by
  ext n
  rw [map_add]
  rcases n.even_or_odd' with ⟨k, rfl | rfl⟩
  · rw [coeff_expand_mul, coeff_mk]
    rcases k with _ | j
    · simp
    · rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, coeff_succ_X_mul,
        coeff_expand_of_not_dvd _ _ _ (by omega)]
      simp
  · rw [coeff_expand_of_not_dvd _ _ _ (by omega), coeff_succ_X_mul, coeff_expand_mul, coeff_mk,
      zero_add]

theorem algebraMap_mem_adjoin (p : DartLean.V_123) :
    algebraMap DartLean.V_123 L p ∈ IntermediateField.adjoin (FractionRing R_123) {t} := by
  set F := IntermediateField.adjoin (FractionRing R_123) {t}
  have hR : ∀ r : R_123, algebraMap R_123 L r ∈ F := fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R_123 (FractionRing R_123) L]
    exact IntermediateField.algebraMap_mem _ _
  have ht : t ∈ F := IntermediateField.subset_adjoin _ _ rfl
  have hE : ∀ q : DartLean.V_123, algebraMap DartLean.V_123 L (E q) ∈ F := fun q ↦ by
    have hXq : (X : DartLean.V_123) * q ∈ R_123 := mem_R_123_of_constantCoeff_eq_zero (by simp)
    have h : algebraMap DartLean.V_123 L (E q) * t ^ 2 = algebraMap R_123 L ⟨X * q, hXq⟩ := by
      rw [algebraMap_R, σ_apply, t, ← map_pow, ← map_mul]
      congr 1
      change E q * X ^ 2 = E (X * q)
      rw [map_mul, expand_X, mul_comm]
    rw [← eq_div_iff (pow_ne_zero 2 t_ne_zero)] at h
    rw [h]
    exact div_mem (hR _) (pow_mem ht 2)
  rw [eq_even_add_odd p, map_add, map_mul]
  exact add_mem (hE _) (mul_mem ht (hE _))

theorem adjoin_t_eq_top : IntermediateField.adjoin (FractionRing R_123) {t} = ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := DartLean.V_123) z
  exact div_mem (algebraMap_mem_adjoin a) (algebraMap_mem_adjoin b)

instance : Module.Finite (FractionRing R_123) L := by
  have h := IntermediateField.adjoin.finiteDimensional isIntegral_t
  rw [adjoin_t_eq_top] at h
  exact Module.Finite.equiv
    (IntermediateField.topEquiv (F := FractionRing R_123) (E := L)).toLinearEquiv

/-- Elements of `L` integral over `R` lie in `ℂ⟦t⟧`. -/
theorem exists_of_isIntegral {z : L} (hz : IsIntegral R_123 z) :
    ∃ p : DartLean.V_123, algebraMap DartLean.V_123 L p = z := by
  have h : IsIntegral DartLean.V_123 z := by
    simpa using IsIntegral.map_of_comp_eq σ (RingHom.id L) (by rfl) hz
  exact IsIntegrallyClosed.isIntegral_iff.mp h

/-- The `t`-coefficient of `σ(r) · p` is `r(0) · p₁`. -/
theorem coeff_one_E_mul (r p : DartLean.V_123) :
    coeff 1 (E r * p) = constantCoeff r * coeff 1 p := by
  rw [coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [coeff_expand_of_not_dvd 2 two_ne_zero r (show ¬ 2 ∣ 1 by omega)]

theorem not_module_finite_L_C : ¬ Module.Finite ↥L_123 ℂ := fun _ => by
  have hcL : IsIntegral ↥L_123 cTrans := Algebra.IsIntegral.isIntegral cTrans
  have halg : Algebra.IsAlgebraic ℚ ↥L_123 := algebraicClosure.isAlgebraic ℚ ℂ
  have hint : Algebra.IsIntegral ℚ ↥L_123 := Algebra.IsAlgebraic.isIntegral
  exact cTrans_transcendental (isIntegral_trans _ hcL).isAlgebraic

/-- **The integral closure of `R_123` in `L` is not a finite `R_123`-module.** -/
theorem not_finite_integralClosure : ¬ Module.Finite R_123 (integralClosure R_123 L) := by
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  have hinj := IsFractionRing.injective DartLean.V_123 L
  choose P hP using fun g : integralClosure R_123 L ↦ exists_of_isIntegral g.property
  have hPeq : ∀ (g : integralClosure R_123 L) (p : DartLean.V_123),
      algebraMap DartLean.V_123 L p = (g : L) → P g = p := fun g p hp ↦ hinj (by rw [hP, hp])
  let D : Submodule ↥L_123 ℂ := Submodule.span ↥L_123 ((fun g ↦ coeff 1 (P g)) '' (s : Set _))
  let N : Submodule R_123 (integralClosure R_123 L) :=
    { carrier := {z | coeff 1 (P z) ∈ D}
      zero_mem' := by
        change coeff 1 (P 0) ∈ D
        rw [hPeq 0 0 (by simp)]
        simp
      add_mem' := by
        intro z w hz hw
        change coeff 1 (P (z + w)) ∈ D
        rw [hPeq (z + w) (P z + P w) (by simp [hP])]
        rw [map_add]
        exact add_mem hz hw
      smul_mem' := by
        intro r z hz
        change coeff 1 (P (r • z)) ∈ D
        rw [hPeq (r • z) (σ r * P z)
          (by rw [map_mul, hP, ← algebraMap_R]; rfl)]
        rw [σ_apply, coeff_one_E_mul]
        have : constantCoeff (r : DartLean.V_123) * coeff 1 (P z) =
            (algebraMap R_123 L_123 r) • coeff 1 (P z) := rfl
        rw [this]
        exact Submodule.smul_mem _ _ hz }
  have hsN : (s : Set _) ⊆ N := fun g hg ↦
    show coeff 1 (P g) ∈ D from Submodule.subset_span ⟨g, hg, rfl⟩
  have htop : (⊤ : Submodule R_123 (integralClosure R_123 L)) ≤ N := by
    rw [← hs]; exact Submodule.span_le.mpr hsN
  have hD : D = ⊤ := by
    refine eq_top_iff.mpr fun b _ ↦ ?_
    have hint : IsIntegral R_123 (algebraMap DartLean.V_123 L (C b * X)) := by
      refine IsIntegral.of_pow two_pos ?_
      have hmem : (C (b ^ 2) * X : DartLean.V_123) ∈ R_123 := mem_R_123_of_constantCoeff_eq_zero (by simp)
      have : algebraMap DartLean.V_123 L (C b * X) ^ 2 = algebraMap R_123 L ⟨C (b ^ 2) * X, hmem⟩ := by
        rw [algebraMap_R, σ_apply, ← map_pow]
        congr 1
        change (C b * X) ^ 2 = E (C (b ^ 2) * X)
        rw [map_mul, expand_X, expand_C, mul_pow, map_pow]
      rw [this]
      exact isIntegral_algebraMap
    let z : integralClosure R_123 L := ⟨_, hint⟩
    have hz : z ∈ N := htop Submodule.mem_top
    have : coeff 1 (P z) ∈ D := hz
    rw [hPeq z (C b * X) rfl, coeff_C_mul, coeff_one_X, mul_one] at this
    exact this
  refine not_module_finite_L_C ⟨⟨s.image fun g ↦ coeff 1 (P g), ?_⟩⟩
  rw [Finset.coe_image]
  exact hD

end R_123

/-- **`RING_000123` is not N-2** (`PROP_000138`). -/
@[dart_ring_property]
theorem not_P_138_R_123 : ¬ P_138 R_123 := by
  rintro ⟨_, _, h⟩
  exact R_123.not_finite_integralClosure (h R_123.L inferInstance)

end DartLean
