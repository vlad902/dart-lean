module

public import DartLean.Slop.RingTheorems.T_101639
public import DartLean.Slop.Divisibility.BezoutOreHelpers
public import DartLean.Slop.ChainConditions.GoldieSemiprime
public import DartLean.Slop.ChainConditions.BezoutNilSupports

@[expose] public section

/-! # Right Ore implies left Ore in directly finite left Bézout rings

Essentiality of principal left ideals gives left cancellation for both factors
of a regular product. Right Ore then makes both factors regular, which also
makes the classical right quotient directly finite. In a cyclic syzygy the
Ore coefficient has a left inverse in this quotient, so it is regular.
No published source for this implication was found.
-/

namespace DartLean
namespace DedekindFiniteBezoutOre

open BezoutNonsingularOre

variable {R : Type*} [Ring R]

/-- If right multiplication by a product is injective, so is right
multiplication by its right factor. -/
theorem right_factor_cancel [IsBezout R] [IsDedekindFiniteMonoid R] {y d : R}
    (hyd : ∀ t : R, t * (y * d) = 0 → t = 0) : ∀ t : R, t * d = 0 → t = 0 := by
  have hy (t : R) (ht : t * y = 0) : t = 0 := hyd t (by rw [← mul_assoc, ht, zero_mul])
  intro t ht
  by_contra ht₀
  have hne : (Ideal.span {y} ⊓ Ideal.span {t} : Ideal R) ≠ ⊥ :=
    BezoutMcCoyCorners.isEssential_span_of_left_regular hy _ (by simpa using ht₀)
  obtain ⟨z, ⟨hzy, hzt⟩, hz⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hzy
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hzt
  have hu : u = 0 := hyd u (by rw [← mul_assoc, ← hv, mul_assoc, ht, mul_zero])
  exact hz (by rw [hu, zero_mul])

/-- In a directly finite left Bézout ring, the right factor of a regular
product is regular. -/
theorem regular_right_factor [IsBezout R] [IsDedekindFiniteMonoid R] {y d : R}
    (h : y * d ∈ nonZeroDivisors R) : d ∈ nonZeroDivisors R :=
  mem_nonZeroDivisors_iff.mpr ⟨fun w hw => (mem_nonZeroDivisors_iff.mp h).1 w
    (by rw [mul_assoc, hw, mul_zero]), right_factor_cancel (mem_nonZeroDivisors_iff.mp h).2⟩

/-- Produce a normalized cyclic syzygy for Ore inputs. The first coefficient
of the relation satisfies two equations from the preimages of the standard
basis rows. -/
theorem leftOre_of_syzygy [IsBezout R] [IsDedekindFiniteMonoid R]
    (hfactor : ∀ {y d : R}, y * d ∈ nonZeroDivisors R → y ∈ nonZeroDivisors R)
    (hcoeff : ∀ {x y α β c q p r : R}, y ∈ nonZeroDivisors R →
      c * x + q * y = 0 → p * c + x * α = 1 → p * q + x * β = 0 →
      r * c + y * α = 0 → r * q + y * β = 1 → c ∈ nonZeroDivisors R) :
    P_94.left R := by
  refine ⟨T_254Aux.oreSetOfExists fun a s => ?_⟩
  obtain ⟨d, x, y, α, β, ha, hs, hd⟩ := DartLean.BezoutNilSupports.exists_left_gcd (inferInstance) a (s : R)
  have hyd : y * d ∈ nonZeroDivisors R := hs ▸ s.property
  have hy := hfactor hyd
  have hxy : α * x + β * y = 1 := by
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff.mp (regular_right_factor hyd)).2
    rw [sub_mul, one_mul, add_mul, mul_assoc, mul_assoc, ← ha, ← hs, ← hd, sub_self]
  obtain ⟨c, q, hq, hgen⟩ := exists_relation_generator (mem_nonZeroDivisors_iff.mp hy).2 hxy
  obtain ⟨p, hp, hpq⟩ := hgen 1 0
  obtain ⟨r, hr, hrq⟩ := hgen 0 1
  simp only [one_mul, zero_mul, add_zero, zero_add] at hp hpq hr hrq
  refine ⟨⟨c, hcoeff hy hq hp hpq hr hrq⟩, -q, ?_⟩
  change c * a = -q * (s : R)
  rw [ha, hs, ← mul_assoc, ← mul_assoc, neg_mul, eq_neg_of_add_eq_zero_left hq]

open GoldieSemiprime OreLocalization in
/-- In a right Ore ring where a left factor of every regular product is
regular, the classical right quotient is directly finite. -/
theorem rightQuotient_dedekindFinite [OreSet (nonZeroDivisors Rᵐᵒᵖ)]
    (hfactor : ∀ {y d : R}, y * d ∈ nonZeroDivisors R → y ∈ nonZeroDivisors R) :
    IsDedekindFiniteMonoid (RightQuotient R) := by
  refine ⟨fun {A B} hAB => ?_⟩
  obtain ⟨b, s, hs, hb⟩ := exists_mul_κ_eq A
  obtain ⟨S, hS⟩ := isUnit_κ hs
  obtain ⟨f, t, ht, hf⟩ := exists_mul_κ_eq ((↑S⁻¹ : RightQuotient R) * B)
  have hbf : b * f = t := κ_injective (by
    rw [map_mul, ← hb, ← hf, ← hS]
    calc
      (A * S) * ((↑S⁻¹ * B) * κ t) = (A * B) * κ t := by
        simp [mul_assoc, ← mul_assoc (↑S : RightQuotient R)]
      _ = κ t := by rw [hAB, one_mul])
  have hbunit : IsUnit (κ b : RightQuotient R) := isUnit_κ (hfactor (hbf ▸ ht))
  have hA : IsUnit A := by
    have h : A = κ b * (↑S⁻¹ : RightQuotient R) := by
      rw [← hb, ← hS, mul_assoc, Units.mul_inv, mul_one]
    rw [h]
    exact hbunit.mul S⁻¹.isUnit
  obtain ⟨U, rfl⟩ := hA
  have hB : B = ↑U⁻¹ := by rw [← one_mul B, ← U.inv_mul, mul_assoc, hAB, mul_one]
  rw [hB, U.inv_mul]

open GoldieSemiprime OreLocalization in
/-- Right Ore and direct finiteness suffice for left Ore in a left Bézout ring. -/
@[dart_ring_theorem]
theorem _root_.DartLean.T_101638 :
    P_67.left R ∧ P_41 R ∧ P_94.right R → P_94.left R := by
  rintro ⟨hb, hdf, hore⟩
  let : IsBezout R := hb
  let : IsDedekindFiniteMonoid R := hdf
  have hfactor {y d : R} (h : y * d ∈ nonZeroDivisors R) : y ∈ nonZeroDivisors R :=
    mem_nonZeroDivisors_iff.mpr ⟨BezoutOre.H_of_P_94_right hore d y (regular_right_factor h) h,
      fun t ht => (mem_nonZeroDivisors_iff.mp h).2 t (by rw [← mul_assoc, ht, zero_mul])⟩
  obtain ⟨ore⟩ := hore
  let : OreSet (nonZeroDivisors Rᵐᵒᵖ) := ore
  let := rightQuotient_dedekindFinite hfactor
  refine leftOre_of_syzygy hfactor fun {x y α _ c _ p r} hy _ hp _ hr _ => ?_
  obtain ⟨Y, hY⟩ := isUnit_κ hy
  have hpQ : κ p * κ c + κ x * κ α = 1 := by rw [← map_mul, ← map_mul, ← map_add, hp, map_one]
  have hrQ : κ r * κ c + (Y : RightQuotient R) * κ α = 0 := by
    rw [hY, ← map_mul, ← map_mul, ← map_add, hr, map_zero]
  let L : RightQuotient R := κ p - κ x * ↑Y⁻¹ * κ r
  have hLc : L * κ c = 1 := by
    calc
      L * κ c = κ p * κ c + κ x * κ α -
          κ x * ↑Y⁻¹ * (κ r * κ c + (Y : RightQuotient R) * κ α) := by
        dsimp [L]
        have hcancel : κ x * ↑Y⁻¹ * ((Y : RightQuotient R) * κ α) = κ x * κ α := by
          rw [mul_assoc (κ x), ← mul_assoc (↑Y⁻¹ : RightQuotient R), Units.inv_mul, one_mul]
        rw [sub_mul, mul_add, hcancel, add_sub_add_right_eq_sub,
          mul_assoc (κ x * ↑Y⁻¹) (κ r) (κ c)]
      _ = 1 := by rw [hpQ, hrQ, mul_zero, sub_zero]
  exact isUnit_κ_iff.mp ⟨⟨κ c, L, IsDedekindFiniteMonoid.mul_eq_one_symm hLc, hLc⟩, rfl⟩

end DedekindFiniteBezoutOre

/-- The opposite-ring form. -/
theorem T_101638_right {R : Type*} [Ring R] :
    P_67.right R ∧ P_41 R ∧ P_94.left R → P_94.right R :=
  fun ⟨hb, hdf, hore⟩ => T_101638 (R := Rᵐᵒᵖ)
    ⟨hb, P_41.symmetric hdf, (RingProperty.left_iff_right_op R).mp hore⟩

end DartLean
