module

public import DartLean.Slop.Rings.R_135.Properties
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

universe u

local instance (prm : R_135.Param.{u}) : IsLocalRing (R_135 prm) := R_135.isLocalRing_A prm

/-- **The maximal ideal of `RING_000135`** (`A = k + rad(B)`) is `rad(B)`: the elements of `A` that
lie in the Jacobson radical of `B`. -/
theorem R_135_mem_maximalIdeal_iff (prm : R_135.Param.{u}) (a : R_135 prm) :
    a ∈ IsLocalRing.maximalIdeal (R_135 prm) ↔ (Subtype.val a : B_135 prm) ∈ Ring.jacobson (B_135 prm) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    obtain ⟨c, r, hr, hcr⟩ := (show ↥(A_135 prm) from a).property
    by_cases hc : c = 0
    · rw [hcr, hc, map_zero, zero_add]
      exact hr
    · exact absurd (R_135.isUnit_of_ne_zero prm hc hr hcr) h
  · intro h hu
    have hu' : IsUnit (Subtype.val a : B_135 prm) := hu.map (A_135 prm).subtype
    obtain ⟨M, hM, -⟩ := Ideal.exists_le_maximal (⊥ : Ideal (B_135 prm)) bot_ne_top
    exact hM.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ring.jacobson_le_of_isMaximal M h) hu')

/-! ### `A ⊆ B ⊆ ℚ⟦x⟧` and the constant term

Every `s ∈ S` lies outside `𝔪 = (x)`, so has nonzero constant term and is a unit of `k⟦x⟧`;
hence `B = S⁻¹R` maps to `k⟦x⟧` (`R_135.toPowerSeries`), extending `R ⊆ k⟦x⟧`.  An element
`c + r` of `A = k + rad(B)` has constant term `c`, because `rad(B) ⊆ 𝔪B` maps into `x·k⟦x⟧`.
So the maximal ideal of `A` is the set of elements with constant term `0`. -/

namespace R_135

variable {k : Type u} [Field k]

theorem isUnit_of_mem_S (prm : R_135.FieldParam k) (s : S_135 prm) :
    IsUnit ((R_135Sub prm).val.toRingHom (s : R_135T prm)) := by
  change IsUnit ((s : R_135T prm) : PowerSeries (R_135k prm))
  rw [PowerSeries.isUnit_iff_constantCoeff, ← cc_135_apply, isUnit_iff_ne_zero]
  intro h
  exact s.property.1 (ker_cc_135 prm ▸ (RingHom.mem_ker.mpr h))

/-- **`B = S⁻¹R → k⟦x⟧`**, `f / s ↦ f · s⁻¹`, extending the inclusion `R ⊆ k⟦x⟧`. -/
noncomputable def toPowerSeries (prm : R_135.FieldParam k) :
    B_135 prm →+* PowerSeries (R_135k prm) :=
  IsLocalization.lift (M := S_135 prm) (g := (R_135Sub prm).val.toRingHom)
    (isUnit_of_mem_S prm)

theorem constantCoeff_toPowerSeries_kToB (prm : R_135.FieldParam k) (c : R_135k prm) :
    PowerSeries.constantCoeff (toPowerSeries prm (kToB_135 prm c)) = c := by
  rw [kToB_eq, toPowerSeries, IsLocalization.lift_eq]
  simp

theorem jacobson_le_ker_constantCoeff (prm : R_135.FieldParam k) :
    Ring.jacobson (B_135 prm) ≤
      RingHom.ker (PowerSeries.constantCoeff.comp (toPowerSeries prm)) := by
  have hsurj : Function.Surjective (PowerSeries.constantCoeff.comp (toPowerSeries prm)) :=
    fun c => ⟨kToB_135 prm c, constantCoeff_toPowerSeries_kToB prm c⟩
  have := RingHom.ker_isMaximal_of_surjective _ hsurj
  exact Ring.jacobson_le_of_isMaximal _

end R_135

/-- **The maximal ideal of `RING_000135`**: viewing `A ⊆ B ⊆ ℚ⟦x⟧` (`R_135.toPowerSeries`), it
consists of the power series with constant term `0`. -/
theorem R_135_mem_maximalIdeal_iff_constantCoeff (prm : R_135.Param.{u}) (a : R_135 prm) :
    a ∈ IsLocalRing.maximalIdeal (R_135 prm) ↔
      PowerSeries.constantCoeff (R_135.toPowerSeries prm (Subtype.val a)) = 0 := by
  rw [R_135_mem_maximalIdeal_iff]
  refine ⟨fun h => R_135.jacobson_le_ker_constantCoeff prm h, fun h => ?_⟩
  obtain ⟨c, r, hr, hcr⟩ := (show ↥(A_135 prm) from a).property
  have hr0 := RingHom.mem_ker.mp (R_135.jacobson_le_ker_constantCoeff prm hr)
  rw [RingHom.comp_apply] at hr0
  have hc : c = 0 := by
    have := h
    rw [show (Subtype.val a : B_135 prm) = kToB_135 prm c + r from hcr, map_add, map_add,
      R_135.constantCoeff_toPowerSeries_kToB, hr0, add_zero] at this
    exact this
  rw [show (Subtype.val a : B_135 prm) = kToB_135 prm c + r from hcr, hc, map_zero, zero_add]
  exact hr

/-- `IsLocalRing.maximalIdeal (R_135 prm)`: the elements of `A ⊆ ℚ⟦x⟧` with constant term `0`
(`R_135_mem_maximalIdeal_iff_constantCoeff`). -/
@[dart_ring_fact]
theorem R_135_maximalIdeal_eq (prm : R_135.Param.{u}) :
    (IsLocalRing.maximalIdeal (R_135 prm) : Set (R_135 prm)) =
      {a : R_135 prm | PowerSeries.constantCoeff (R_135.toPowerSeries prm (Subtype.val a)) = 0} :=
  Set.ext fun y => R_135_mem_maximalIdeal_iff_constantCoeff (a := y)

/-- **The Jacobson radical of `RING_000135`** is its maximal ideal: the elements of
`A ⊆ ℚ⟦x⟧` with constant term `0`. -/
theorem R_135_mem_jacobson_iff (prm : R_135.Param.{u}) (a : R_135 prm) :
    a ∈ Ring.jacobson (R_135 prm) ↔
      PowerSeries.constantCoeff (R_135.toPowerSeries prm (Subtype.val a)) = 0 := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact R_135_mem_maximalIdeal_iff_constantCoeff prm a

/-- `Ring.jacobson (R_135 prm)`: the elements of `A ⊆ ℚ⟦x⟧` with constant term `0`
(`R_135_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_135_jacobson_eq (prm : R_135.Param.{u}) :
    (Ring.jacobson (R_135 prm) : Set (R_135 prm)) =
      {a : R_135 prm | PowerSeries.constantCoeff (R_135.toPowerSeries prm (Subtype.val a)) = 0} :=
  Set.ext fun y => R_135_mem_jacobson_iff (a := y)

theorem R_135_mem_units_iff (prm : R_135.Param.{u}) (a : R_135 prm) :
    a ∈ units (R_135 prm) ↔
      PowerSeries.constantCoeff (R_135.toPowerSeries prm (Subtype.val a)) ≠ 0 := by
  rw [mem_units_iff_notMem_jacobson_of_isLocalRing, R_135_mem_jacobson_iff]

/-- `units (R_135 prm)`: the elements of `A ⊆ ℚ⟦x⟧` with nonzero constant term
(`R_135_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_135_units_eq (prm : R_135.Param.{u}) :
    (units (R_135 prm) : Set (R_135 prm)) =
      {a : R_135 prm | PowerSeries.constantCoeff (R_135.toPowerSeries prm (Subtype.val a)) ≠ 0} :=
  Set.ext fun y => R_135_mem_units_iff (a := y)

end DartLean
