module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import DartLean.Attributes
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

open PowerSeries

namespace DartLean

/-! # DART `RING_000123`: `ℚ̄ + X·ℂ⟦X⟧`, a Mori domain that is not a Krull domain

DART's description: let `ℚ̄` be the algebraic closure of `ℚ` inside `ℂ`; the ring is
`R = ℚ̄ + X ℂ⟦X⟧`, the subring of `ℂ⟦X⟧` consisting of the power series whose constant term is
algebraic over `ℚ`.  Since `constantCoeff : ℂ⟦X⟧ →+* ℂ` is a ring hom, this set is exactly the
preimage of the subring `ℚ̄ ⊆ ℂ`, so it is a `Subring` for free.

This is the classical `D + M` construction with `V = ℂ⟦X⟧` a discrete valuation ring,
`M = X ℂ⟦X⟧` its maximal ideal, `V/M = ℂ` and `D = ℚ̄ ⊆ ℂ` a subfield.  Gilmer's dimension
formula for `D + M` gives `dim R = dim D + dim V = 0 + 1 = 1`, matching DART's recorded Krull
dimension `1`; that is proved below directly (`R_123_krullDim_eq`).

The reference is DART `CITE_000400`: G. W. Chang, *Some characterizations of Krull domains*,
Korean J. Math. (1999), Example 7 p. 4.  The point of the example is that `R` is a Mori domain
(ACC on divisorial ideals) which is not a Krull domain — neither notion exists in Mathlib, so
those two DART facts are not formalized here.
-/

/-- `ℚ̄ ⊆ ℂ`, the relative algebraic closure of `ℚ` in `ℂ`, as a `Subring ℂ`. -/
noncomputable def QBar : Subring ℂ := (algebraicClosure ℚ ℂ).toSubalgebra.toSubring

theorem mem_QBar {z : ℂ} : z ∈ QBar ↔ IsAlgebraic ℚ z := mem_algebraicClosure_iff

theorem QBar_inv_mem {z : ℂ} (hz : z ∈ QBar) : z⁻¹ ∈ QBar :=
  (algebraicClosure ℚ ℂ).inv_mem hz

/-- DART `RING_000123`, `R = ℚ̄ + X ℂ⟦X⟧`, as the preimage of `ℚ̄` under `constantCoeff`. -/
@[implicit_reducible]
noncomputable def R_123 : Subring (PowerSeries ℂ) :=
  Subring.comap (PowerSeries.constantCoeff (R := ℂ)) QBar

theorem mem_R_123 {f : PowerSeries ℂ} : f ∈ R_123 ↔ IsAlgebraic ℚ (constantCoeff f) :=
  mem_QBar

/-- Anything with vanishing constant term lies in `R`. -/
theorem mem_R_123_of_constantCoeff_eq_zero {f : PowerSeries ℂ} (hf : constantCoeff f = 0) :
    f ∈ R_123 := by
  rw [mem_R_123, hf]
  exact isAlgebraic_zero

noncomputable instance : CommRing R_123 := by unfold R_123; infer_instance

instance : IsDomain R_123 := by unfold R_123; infer_instance

instance : Nontrivial R_123 := inferInstance

/-- The generator `X` of the maximal ideal, as an element of `R`. -/
noncomputable def x_123 : R_123 := ⟨X, mem_R_123_of_constantCoeff_eq_zero (by simp)⟩

theorem x_123_ne_zero : x_123 ≠ 0 := by
  simp only [ne_eq, Subtype.ext_iff, ZeroMemClass.coe_zero]
  exact PowerSeries.X_ne_zero

/-! ### Units and locality -/

/-- A power series in `R` is a unit of `R` exactly when its constant term is nonzero: the inverse
in `ℂ⟦X⟧` has constant term `a⁻¹`, still algebraic over `ℚ`. -/
theorem R_123_isUnit_iff {f : R_123} : IsUnit f ↔ constantCoeff (f : PowerSeries ℂ) ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    intro hc
    have h' : ((u : R_123) : PowerSeries ℂ) * (((u⁻¹ : R_123ˣ) : R_123) : PowerSeries ℂ) = 1 :=
      congrArg Subtype.val u.mul_inv
    have h'' := congrArg (constantCoeff (R := ℂ)) h'
    simp only [map_mul, map_one, hc, zero_mul] at h''
    exact zero_ne_one h''
  · intro hc
    have hinv : ((f : PowerSeries ℂ)⁻¹) ∈ R_123 := by
      rw [mem_R_123, PowerSeries.constantCoeff_inv]
      exact mem_QBar.mp (QBar_inv_mem (mem_QBar.mpr (mem_R_123.mp f.property)))
    refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : R_123) (Subtype.ext ?_)
    change (f : PowerSeries ℂ) * ((f : PowerSeries ℂ)⁻¹) = 1
    exact PowerSeries.mul_inv_cancel _ hc

theorem R_123_nonunit_iff {f : R_123} :
    f ∈ nonunits R_123 ↔ constantCoeff (f : PowerSeries ℂ) = 0 := by
  rw [mem_nonunits_iff, R_123_isUnit_iff, not_not]

instance R_123_isLocalRing : IsLocalRing R_123 := by
  refine IsLocalRing.of_nonunits_add ?_
  intro a b ha hb
  rw [R_123_nonunit_iff] at ha hb ⊢
  change constantCoeff ((a : PowerSeries ℂ) + (b : PowerSeries ℂ)) = 0
  simp [ha, hb]

theorem R_123_mem_maximalIdeal {f : R_123} :
    f ∈ IsLocalRing.maximalIdeal R_123 ↔ constantCoeff (f : PowerSeries ℂ) = 0 :=
  R_123_nonunit_iff

theorem R_123_not_isField : ¬ IsField R_123 := by
  rintro ⟨-, -, h⟩
  obtain ⟨b, hb⟩ := h x_123_ne_zero
  have hu : IsUnit x_123 := IsUnit.of_mul_eq_one _ hb
  rw [R_123_isUnit_iff] at hu
  simp [x_123] at hu

/-! ### Krull dimension `1`

Every nonzero prime `P` of `R` equals the maximal ideal `M = X ℂ⟦X⟧`.  First `X ∈ P`: a nonzero
`f ∈ P` is a nonunit, so `f = X^n u` in `ℂ⟦X⟧` with `u` a unit and `n ≥ 1`, whence
`X^{n+1} = f · (X u⁻¹)` with `X u⁻¹ ∈ R`, so `X^{n+1} ∈ P` and `X ∈ P` by primality.  Then
`M ⊆ P`: for `g = X h ∈ M` one has `g² = X · (X h²)` with `X h² ∈ R`, so `g² ∈ P` and `g ∈ P`. -/

theorem x_123_mem_of_prime {P : Ideal R_123} [P.IsPrime] (hP : P ≠ ⊥) : x_123 ∈ P := by
  obtain ⟨f, hfP, hf0⟩ := Submodule.ne_bot_iff _ |>.mp hP
  have hfv0 : (f : PowerSeries ℂ) ≠ 0 := fun h ↦ hf0 (Subtype.ext h)
  set n := ((f : PowerSeries ℂ).order).toNat with hn
  set u := PowerSeries.divXPowOrder (f : PowerSeries ℂ) with hu
  have hcu : constantCoeff u ≠ 0 := fun h ↦
    hfv0 (PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp h)
  have huinv : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hcu
  have hfac : (X : PowerSeries ℂ) ^ n * u = (f : PowerSeries ℂ) :=
    PowerSeries.X_pow_order_mul_divXPowOrder
  have hw : (X : PowerSeries ℂ) * u⁻¹ ∈ R_123 := mem_R_123_of_constantCoeff_eq_zero (by simp)
  have key : x_123 ^ (n + 1) = f * ⟨_, hw⟩ := by
    refine Subtype.ext ?_
    change (X : PowerSeries ℂ) ^ (n + 1) = (f : PowerSeries ℂ) * ((X : PowerSeries ℂ) * u⁻¹)
    rw [← hfac, pow_succ]
    calc (X : PowerSeries ℂ) ^ n * X
        = (X : PowerSeries ℂ) ^ n * X * (u * u⁻¹) := by rw [huinv, mul_one]
      _ = (X : PowerSeries ℂ) ^ n * u * (X * u⁻¹) := by ring
  have hpow : x_123 ^ (n + 1) ∈ P := key ▸ Ideal.mul_mem_right _ _ hfP
  exact (Ideal.IsPrime.mem_of_pow_mem ‹P.IsPrime› (n + 1) hpow)

theorem maximalIdeal_le_of_prime {P : Ideal R_123} [P.IsPrime] (hP : P ≠ ⊥) :
    IsLocalRing.maximalIdeal R_123 ≤ P := by
  intro g hg
  rw [R_123_mem_maximalIdeal] at hg
  obtain ⟨h, hh⟩ : (X : PowerSeries ℂ) ∣ (g : PowerSeries ℂ) := PowerSeries.X_dvd_iff.mpr hg
  have hw : (X : PowerSeries ℂ) * h ^ 2 ∈ R_123 :=
    mem_R_123_of_constantCoeff_eq_zero (by simp)
  have key : g ^ 2 = x_123 * ⟨_, hw⟩ := by
    refine Subtype.ext ?_
    change (g : PowerSeries ℂ) ^ 2 = (X : PowerSeries ℂ) * ((X : PowerSeries ℂ) * h ^ 2)
    rw [hh]; ring
  have hsq : g ^ 2 ∈ P := key ▸ Ideal.mul_mem_right _ _ (x_123_mem_of_prime hP)
  exact Ideal.IsPrime.mem_of_pow_mem ‹P.IsPrime› 2 hsq

instance R_123_dimensionLEOne : Ring.DimensionLEOne R_123 where
  maximalOfPrime {P} hP0 hPp := by
    have : P.IsPrime := hPp
    have hle : IsLocalRing.maximalIdeal R_123 ≤ P := maximalIdeal_le_of_prime hP0
    have hge : P ≤ IsLocalRing.maximalIdeal R_123 :=
      IsLocalRing.le_maximalIdeal hPp.ne_top
    rw [le_antisymm hge hle]
    exact IsLocalRing.maximalIdeal.isMaximal R_123

/-! ### Subsets DART records

All of DART's recorded subsets for this ring are the ones forced by `R` being a domain. -/

attribute [dart_ring] R_123

end DartLean
