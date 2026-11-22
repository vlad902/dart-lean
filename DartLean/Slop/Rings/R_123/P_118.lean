module

public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.Rings.R_123.Def
public import DartLean.Slop.RingProperties.P_119.Def
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

@[expose] public section

open PowerSeries

namespace DartLean

/-! # `RING_000123 = ℚ̄ + X ℂ⟦X⟧` is a normal ring (`PROP_000118`, **has**)

The classical `D + M` argument, with `V = ℂ⟦X⟧` a DVR, `M = XℂX⟦X⟧` and `D = ℚ̄` a subfield of
`V/M = ℂ` that is **algebraically closed in `ℂ`** (it *is* the algebraic closure of `ℚ` there).

`Frac R = Frac V = ℂ((X))`, because `f/g = (Xf)/(Xg)` and `Xf, Xg ∈ R`.  If `z ∈ Frac R` is
integral over `R`, then it is integral over `V`, which is integrally closed, so `z = v ∈ V`.
Applying the ring map `constantCoeff : V → ℂ` to a monic relation for `v` over `R` shows that
`c = constantCoeff v` is integral over the image `ℚ̄` of `R`, hence algebraic over `ℚ` (as `ℚ̄` is
algebraic over `ℚ`), hence `c ∈ ℚ̄`, i.e. `v ∈ R`.

Normality (in the Stacks sense `IsNormalRing`: every localization at a prime is an integrally
closed domain) then follows from `isIntegrallyClosed_of_isLocalization`, since every prime
complement of a domain consists of nonzerodivisors. -/

/-- `V = ℂ⟦X⟧`. -/
abbrev V_123 := PowerSeries ℂ

/-- `K = Frac ℂ⟦X⟧`, which is also `Frac R`. -/
abbrev K_123 := FractionRing (PowerSeries ℂ)

/-- `ℚ̄ ⊆ ℂ` as an intermediate field (`QBar` is its underlying subring). -/
noncomputable abbrev L_123 : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

noncomputable instance : Algebra ↥R_123 V_123 := (R_123.subtype).toAlgebra

theorem algebraMap_R_123_K (r : R_123) :
    algebraMap ↥R_123 K_123 r = algebraMap V_123 K_123 (r : PowerSeries ℂ) := rfl

theorem algebraMap_R_123_V (r : R_123) : algebraMap ↥R_123 V_123 r = (r : PowerSeries ℂ) := rfl

theorem algebraMap_R_123_V_injective :
    Function.Injective (algebraMap ↥R_123 V_123) := Subtype.val_injective

/-! ### `Frac R = Frac ℂ⟦X⟧` -/

theorem X_mul_mem_R_123 (f : PowerSeries ℂ) : (X : PowerSeries ℂ) * f ∈ R_123 :=
  mem_R_123_of_constantCoeff_eq_zero (by simp)

instance R_123_isFractionRing : IsFractionRing ↥R_123 K_123 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    have h1 : algebraMap V_123 K_123 (y : PowerSeries ℂ) = 0 := h0
    have h2 : (y : PowerSeries ℂ) = (0 : PowerSeries ℂ) :=
      IsFractionRing.injective V_123 K_123 (by rw [h1, map_zero])
    exact hy0 (Subtype.ext h2)
  · intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := V_123) z
    have hb0 : (b : PowerSeries ℂ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have hXb0 : (X : PowerSeries ℂ) * b ≠ 0 := mul_ne_zero PowerSeries.X_ne_zero hb0
    have hbK : algebraMap V_123 K_123 b ≠ 0 := fun h ↦
      hb0 (IsFractionRing.injective V_123 K_123 (by rw [h, map_zero]))
    refine ⟨(⟨⟨(X : PowerSeries ℂ) * a, X_mul_mem_R_123 a⟩,
      ⟨⟨(X : PowerSeries ℂ) * b, X_mul_mem_R_123 b⟩,
        mem_nonZeroDivisors_iff_ne_zero.mpr (fun h ↦ hXb0 (congrArg Subtype.val h))⟩⟩), ?_⟩
    change algebraMap V_123 K_123 a / algebraMap V_123 K_123 b
        * algebraMap V_123 K_123 ((X : PowerSeries ℂ) * b)
      = algebraMap V_123 K_123 ((X : PowerSeries ℂ) * a)
    rw [map_mul, map_mul]
    field_simp
  · intro x y hxy
    refine ⟨1, ?_⟩
    have h1 : algebraMap V_123 K_123 (x : PowerSeries ℂ)
        = algebraMap V_123 K_123 (y : PowerSeries ℂ) := hxy
    rw [Subtype.ext (IsFractionRing.injective V_123 K_123 h1)]

/-! ### The residue map `R → ℚ̄` -/

noncomputable instance : Algebra ↥R_123 ℂ :=
  (((PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ)).comp R_123.subtype).toAlgebra

theorem algebraMap_R_123_C (r : R_123) :
    algebraMap ↥R_123 ℂ r = constantCoeff (r : PowerSeries ℂ) := rfl

/-- `constantCoeff`, as an `R`-algebra map `ℂ⟦X⟧ → ℂ`. -/
noncomputable def cc_123 : V_123 →ₐ[↥R_123] ℂ where
  toRingHom := (PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ)
  commutes' _ := rfl

noncomputable instance : Algebra ↥R_123 ↥L_123 :=
  (RingHom.codRestrict (((PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ)).comp R_123.subtype)
    L_123.toSubring (fun r ↦ mem_algebraicClosure_iff.mpr (mem_R_123.mp r.property))).toAlgebra

instance : IsScalarTower ↥R_123 ↥L_123 ℂ :=
  IsScalarTower.of_algebraMap_eq (R := ↥R_123) (S := ↥L_123) (A := ℂ) (fun _ ↦ rfl)

/-! ### `R` is integrally closed -/

theorem isIntegrallyClosed_R_123 : IsIntegrallyClosed ↥R_123 := by
  rw [isIntegrallyClosed_iff K_123]
  intro x hx
  -- `x` is integral over `ℂ⟦X⟧`, which is integrally closed, so `x = v ∈ ℂ⟦X⟧`
  have hxV : IsIntegral V_123 x := hx.tower_top
  obtain ⟨v, hv⟩ := (isIntegrallyClosed_iff (R := V_123) K_123).mp inferInstance hxV
  -- pull the integrality back to `v`
  have hvInt : IsIntegral ↥R_123 v := by
    refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom ↥R_123 V_123 K_123) ?_).mp ?_
    · exact IsFractionRing.injective V_123 K_123
    · rw [show (IsScalarTower.toAlgHom ↥R_123 V_123 K_123) v = x from hv]
      exact hx
  -- push it through `constantCoeff`
  have hcInt : IsIntegral ↥R_123 (constantCoeff v) :=
    RingHom.IsIntegralElem.map (f := algebraMap ↥R_123 V_123) hvInt
      (PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ)
  have hcL : IsIntegral ↥L_123 (constantCoeff v) := hcInt.tower_top
  have halg : Algebra.IsAlgebraic ℚ ↥L_123 := algebraicClosure.isAlgebraic ℚ ℂ
  have hint : Algebra.IsIntegral ℚ ↥L_123 := Algebra.IsAlgebraic.isIntegral
  have hcQ : IsIntegral ℚ (constantCoeff v) := isIntegral_trans _ hcL
  exact ⟨⟨v, mem_R_123.mpr hcQ.isAlgebraic⟩, hv⟩

/-! ### Normality -/

theorem isNormalRing_R_123 : IsNormalRing ↥R_123 := by
  have _ := isIntegrallyClosed_R_123
  intro p hp
  have _ : p.IsPrime := hp
  refine ⟨?_, ?_⟩
  · exact IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
  · exact isIntegrallyClosed_of_isLocalization (Localization.AtPrime p) p.primeCompl
      p.primeCompl_le_nonZeroDivisors

/-- DART records `RING_000123 × PROP_000118` ("normal") as **has**. -/
@[dart_ring_property]
theorem P_118_R_123 : P_118 R_123 :=
  ⟨CommMagma.to_isCommutative, fun p hp ↦ isNormalRing_R_123 p hp⟩

end DartLean
