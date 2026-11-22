module

public import DartLean.Slop.RingProperties.P_145.Def
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public section

universe u

namespace DartLean

/-! # Goldman domains from a "divides a power of `u`" criterion

`P_145` ("Goldman domain", a.k.a. G-domain) asks for a nonzero `u : R` with
`Frac R = R[u⁻¹]`, encoded as `IsLocalization.Away u (FractionRing R)`.

`isLocalization_away_fractionRing_of_forall_dvd_pow` below is the cheap, completely general
criterion: it is enough that **every nonzero element of `R` divides some power of `u`**.  This is
the only thing the `surj` field of `IsLocalization` needs, and the other two fields are free in a
domain (the powers of `u` are nonzero, hence units in the fraction field, and `algebraMap` into
the fraction field is injective).

Applying it with `u` a uniformizer gives `P_145_of_isDiscreteValuationRing`: **every discrete
valuation ring is a Goldman domain**, which is DART's `PROP_000145` for `RING_000027` (`ℝ[[x]]`),
`RING_000069` (`ℤ_(2)`), `RING_000084` (`ℤ₂`) and `RING_000184` (`ℚ[[X]]`) in one line each.

DART's own reason text for these cells is the Noetherian criterion "a Noetherian domain is a
Goldman domain iff it is semilocal of Krull dimension `1`" (`RING_000069`) / "the intersection of
the nonzero primes is nonzero" (`RING_000184`); the divisibility criterion is a strictly cheaper
route to the same conclusion for these rings and needs no Noetherian hypothesis at all.
-/

variable {R : Type u} [CommRing R] [IsDomain R]

/-- If every nonzero element of the domain `R` divides some power of `u ≠ 0`, then the field of
fractions of `R` is `R[u⁻¹]`. -/
theorem isLocalization_away_fractionRing_of_forall_dvd_pow (u : R) (hu : u ≠ 0)
    (h : ∀ b : R, b ≠ 0 → ∃ n : ℕ, b ∣ u ^ n) :
    IsLocalization.Away u (FractionRing R) := by
  have hinj : Function.Injective (algebraMap R (FractionRing R)) :=
    IsFractionRing.injective R (FractionRing R)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    have hne : algebraMap R (FractionRing R) (u ^ n) ≠ 0 := fun hz =>
      pow_ne_zero n hu (hinj (by simpa using hz))
    exact isUnit_iff_ne_zero.mpr hne
  · intro z
    obtain ⟨⟨a, b, hb⟩, hab⟩ :=
      IsLocalization.surj (M := nonZeroDivisors R) (S := FractionRing R) z
    simp only at hab
    obtain ⟨n, c, hc⟩ := h b (mem_nonZeroDivisors_iff_ne_zero.mp hb)
    refine ⟨⟨a * c, ⟨u ^ n, n, rfl⟩⟩, ?_⟩
    simp only
    rw [hc, map_mul, ← mul_assoc, hab, ← map_mul]
  · intro x y hxy
    exact ⟨1, by rw [hinj hxy]⟩

/-- A domain in which every nonzero element divides a power of some fixed nonzero `u` is a
Goldman domain (`PROP_000145`). -/
theorem P_145_of_forall_dvd_pow (u : R) (hu : u ≠ 0)
    (h : ∀ b : R, b ≠ 0 → ∃ n : ℕ, b ∣ u ^ n) : P_145 R := by
  refine ⟨CommMagma.to_isCommutative, ?_⟩
  exact ⟨inferInstance, u, hu, isLocalization_away_fractionRing_of_forall_dvd_pow u hu h⟩

/-- **A discrete valuation ring is a Goldman domain.**  Every nonzero `b` is `unit * π ^ n` for a
uniformizer `π`, so `b ∣ π ^ n`; `P_145_of_forall_dvd_pow` then gives `Frac R = R[π⁻¹]`. -/
theorem P_145_of_isDiscreteValuationRing [IsDiscreteValuationRing R] : P_145 R := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  refine P_145_of_forall_dvd_pow π hπ.ne_zero ?_
  intro b hb
  obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hπ
  refine ⟨n, (v⁻¹ : Rˣ), ?_⟩
  rw [hv, mul_right_comm, Units.mul_inv, one_mul]

end DartLean
