module

public import DartLean.Slop.Rings.R_111.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

universe u

/-- The units of `A[[x; φ]]` are the series whose constant term is a unit of the coefficient ring
`A = F[y]_{(y)}`. -/
theorem R_111_mem_units_iff (prm : R_111.Param.{u}) (f : R_111 prm) :
    f ∈ units (R_111 prm) ↔ IsUnit ((MulOpposite.unop f : R_111Op prm).coeff 0) := by
  change IsUnit (f : (R_111Op prm)ᵐᵒᵖ) ↔ _
  rw [← isUnit_unop]
  exact SkewPowerSeries.isUnit_iff_isUnit_constantCoeff

/-- `units (R_111 prm)` as a set (`R_111_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_111_units_eq (prm : R_111.Param.{u}) :
    (units (R_111 prm) : Set (R_111 prm)) =
      {f : R_111 prm | IsUnit ((MulOpposite.unop f : R_111Op prm).coeff 0)} :=
  Set.ext fun y => R_111_mem_units_iff (f := y)

namespace R_111

/-- Evaluation at `y = 0` on `A = F[y]_{1 + yF[y]}`: `f/(1 + yg) ↦ f(0)`. -/
noncomputable def ev0 (prm : Param.{u}) : Aalg prm →+* F prm :=
  IsLocalization.lift (M := den prm) (S := Aalg prm) (g := Polynomial.constantCoeff)
    fun s => by
      rw [isUnit_iff_ne_zero, Polynomial.constantCoeff_apply, coeff_zero_of_mem_den prm s.property]
      exact one_ne_zero

theorem ev0_algebraMap (prm : Param.{u}) (p : Polynomial (F prm)) :
    ev0 prm (algebraMap _ (Aalg prm) p) = p.coeff 0 := by
  rw [ev0, IsLocalization.lift_eq, Polynomial.constantCoeff_apply]

/-- **The units of `A`**: `a ∈ A` is a unit iff it does not vanish at `y = 0`.  So `A` is local
with maximal ideal `yA`. -/
theorem isUnit_iff_ev0_ne_zero (prm : Param.{u}) (a : Aalg prm) : IsUnit a ↔ ev0 prm a ≠ 0 := by
  constructor
  · intro h
    exact (h.map (ev0 prm)).ne_zero
  · intro h
    obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (den prm) a
    have hspec := IsLocalization.mk'_spec (Aalg prm) p s
    have hp : p.coeff 0 = ev0 prm (IsLocalization.mk' (Aalg prm) p s) := by
      have := congrArg (ev0 prm) hspec
      rw [map_mul, ev0_algebraMap, ev0_algebraMap, coeff_zero_of_mem_den prm s.property, mul_one] at this
      exact this.symm
    set c := p.coeff 0 with hc
    have hc0 : c ≠ 0 := hp ▸ h
    have hden : p * Polynomial.C c⁻¹ ∈ den prm := by
      have h0 : (p * Polynomial.C c⁻¹ - 1).coeff 0 = 0 := by
        rw [Polynomial.coeff_sub, Polynomial.coeff_mul_C, AddMonoidAlgebra.coeff_one_zero, ← hc,
          mul_inv_cancel₀ hc0, sub_self]
      obtain ⟨g, hg⟩ := Polynomial.X_dvd_iff.mpr h0
      exact ⟨g, by rw [← hg]; ring⟩
    have hu : IsUnit (algebraMap _ (Aalg prm) p) := by
      have := IsLocalization.map_units (Aalg prm) (⟨_, hden⟩ : den prm)
      rw [map_mul] at this
      exact isUnit_of_mul_isUnit_left this
    rw [← hspec] at hu
    exact (IsUnit.mul_iff.mp hu).1

end R_111

/-- A series of `R_111` is a non-unit iff its constant term (in `A`) vanishes at `y = 0`. -/
theorem R_111_not_isUnit_iff (prm : R_111.Param.{u}) (f : R_111 prm) :
    ¬ IsUnit f ↔ R_111.ev0 prm ((MulOpposite.unop f : R_111Op prm).coeff 0) = 0 := by
  rw [show ¬ IsUnit f ↔ ¬ IsUnit ((MulOpposite.unop f : R_111Op prm).coeff 0) from
    not_congr (R_111_mem_units_iff prm f), R_111.isUnit_iff_ev0_ne_zero, not_not]

/-- `R_111 = A[[x; φ]]` is a **local ring**: the non-units (constant term in `yA`) are closed under
addition. -/
instance R_111_isLocalRing (prm : R_111.Param.{u}) : IsLocalRing (R_111 prm) :=
  IsLocalRing.of_nonunits_add fun a b ha hb => by
    rw [mem_nonunits_iff, R_111_not_isUnit_iff] at ha hb ⊢
    have hab : (MulOpposite.unop (a + b) : R_111Op prm) = MulOpposite.unop a + MulOpposite.unop b :=
      rfl
    rw [hab, SkewPowerSeries.coeff_add (A := R_111.Aalg prm) (σ := R_111.φ prm), (R_111.ev0 prm).map_add, ha, hb,
      add_zero]

/-- **`SUBSET_000001` for `RING_000111`**: `J(R)` is the set of series `∑ aₙxⁿ` whose constant
term `a₀ ∈ A = F[y]_{1+yF[y]}` vanishes at `y = 0`, i.e. `a₀ ∈ yA`. -/
theorem R_111_mem_jacobson_iff (prm : R_111.Param.{u}) (f : R_111 prm) :
    f ∈ Ring.jacobson (R_111 prm) ↔
      R_111.ev0 prm ((MulOpposite.unop f : R_111Op prm).coeff 0) = 0 := by
  rw [IsLocalRing.jacobson_eq_nonunitsIdeal, IsLocalRing.mem_nonunitsIdeal]
  exact R_111_not_isUnit_iff prm f

/-- `Ring.jacobson (R_111 prm)` as a set (`R_111_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_111_jacobson_eq (prm : R_111.Param.{u}) :
    (Ring.jacobson (R_111 prm) : Set (R_111 prm)) =
      {f : R_111 prm | R_111.ev0 prm ((MulOpposite.unop f : R_111Op prm).coeff 0) = 0} :=
  Set.ext fun y => R_111_mem_jacobson_iff (f := y)

/-- **`SUBSET_000010` for `RING_000111`**: the unique maximal (left = right) ideal, the ideal of
non-units, is `J(R)`. -/
theorem R_111_mem_maximalIdeal_iff (prm : R_111.Param.{u}) (f : R_111 prm) :
    f ∈ IsLocalRing.nonunitsIdeal (R_111 prm) ↔
      R_111.ev0 prm ((MulOpposite.unop f : R_111Op prm).coeff 0) = 0 := by
  rw [IsLocalRing.mem_nonunitsIdeal]
  exact R_111_not_isUnit_iff prm f

@[dart_ring_fact]
theorem R_111_maximalIdeal_eq (prm : R_111.Param.{u}) :
    (IsLocalRing.nonunitsIdeal (R_111 prm) : Set (R_111 prm)) = {f | R_111.ev0 prm ((MulOpposite.unop f : R_111Op prm).coeff 0) = 0} :=
  Set.ext (R_111_mem_maximalIdeal_iff prm)

end DartLean
