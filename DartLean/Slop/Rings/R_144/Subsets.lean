module

public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Rings.R_144.Def
public import DartLean.Slop.Socle.SocleDomain

@[expose] public section

open HahnSeries

namespace DartLean

variable {prm : R_144.Param}

/-! # The maximal ideals `M₁`, `M₂` of `RING_000144` (Osofsky's Type I ring)

DART's reason: "`n` maximal ideals by design (`n = 2` in this ring)".  `R_144 = D₁ ∩ D₂` is the
intersection of two valuation rings of `F = ℂ((x^ℚ))`, and each `Dᵢ` cuts out a maximal ideal
`Mᵢ = {f ∈ R_144 | vᵢ f > 0}` with residue field `ℂ` (the same argument as `M144_isMaximal`,
here factored through an arbitrary "`vᵢ`-shaped" ring hom `g : R_144 →+* F` so that it can be run
twice).  And `M₁ ⊓ M₂ ≤ J(R_144)`, because an element with `v₁ = v₂ = 0` has its inverse in both `D₁` and
`D₂`, hence in `R_144`.

Depends, through `phi144`, on `F144_isAlgClosed` — proved in
`DartLean/Slop/Valuation/HahnAlgClosed.lean`. -/

/-- The `φ⁻¹`-twisted inclusion `R_144 →+* F144`; `D₂`-membership of `f` is exactly
`D₁`-membership of `incl144₂ f`. -/
noncomputable def incl144₂ (prm : R_144.Param) : R_144 prm →+* F144 := ((phi144 prm).symm : F144 →+*
    F144).comp (incl144 prm)

@[simp] theorem incl144₂_apply (f : R_144 prm) : incl144₂ prm f = (phi144 prm).symm (incl144 prm
    f) := rfl

theorem v144_nonneg_of_mem₂ (f : R_144 prm) : 0 ≤ v144 (incl144₂ prm f) := incl144_mem_D144₂ f

/-- The ideal of elements of strictly positive `g`-valuation. -/
def M144of (g : R_144 prm →+* F144) (hg : ∀ f, 0 ≤ v144 (g f)) : Ideal (R_144 prm) where
  carrier := {f : R_144 prm | 0 < v144 (g f)}
  zero_mem' := by
    change (0 : WithTop ℚ) < v144 (g 0)
    rw [map_zero, AddValuation.map_zero]
    exact zero_lt_top_144
  add_mem' := by
    intro a b ha hb
    change (0 : WithTop ℚ) < v144 (g (a + b))
    rw [map_add]
    exact lt_of_lt_of_le (lt_min ha hb) (AddValuation.map_add _ _ _)
  smul_mem' := by
    intro c f hf
    change (0 : WithTop ℚ) < v144 (g (c • f))
    rw [smul_eq_mul, map_mul, AddValuation.map_mul]
    calc (0 : WithTop ℚ) < v144 (g f) := hf
      _ ≤ v144 (g c) + v144 (g f) := le_add_of_nonneg_left (hg c)

@[simp] theorem mem_M144of {g : R_144 prm →+* F144} {hg : ∀ f, 0 ≤ v144 (g f)} (f : R_144 prm) :
    f ∈ M144of g hg ↔ 0 < v144 (g f) := Iff.rfl

/-- Each of the two "positive valuation" ideals is maximal, with residue field `ℂ`: this is
`M144_isMaximal`'s proof, run for an arbitrary `g` that is nonnegative on `R_144` and restricts
to the identity on the constants `ℂ ⊆ R_144`. -/
theorem M144of_isMaximal (g : R_144 prm →+* F144) (hg : ∀ f, 0 ≤ v144 (g f))
    (hc : ∀ c : ℂ, g (c_R144 prm c) = algebraMap ℂ F144 c) : (M144of g hg).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h
    rw [mem_M144of, map_one, AddValuation.map_one] at h
    exact lt_irrefl _ h
  · intro J f hJ hfM hfJ
    have hf0 : 0 ≤ v144 (g f) := hg f
    have hfne : g f ≠ 0 := by
      intro hz
      exact hfM (by rw [mem_M144of, hz, AddValuation.map_zero]; exact zero_lt_top_144)
    have hveq : v144 (g f) = ((0 : ℚ) : WithTop ℚ) := by
      rw [mem_M144of] at hfM
      push Not at hfM
      exact le_antisymm (by simpa using hfM) (by simpa using hf0)
    have hord : (g f).order = 0 := by
      rw [HahnSeries.addVal_apply_of_ne hfne] at hveq
      exact_mod_cast hveq
    set c : ℂ := (g f).coeff 0 with hcdef
    have hcne : c ≠ 0 := by
      rw [hcdef, ← hord]
      exact fun h => hfne (HahnSeries.coeff_order_eq_zero.mp h)
    have hmem : c_R144 prm c⁻¹ * f - 1 ∈ M144of g hg := by
      have hD : 0 ≤ v144 (g (c_R144 prm c⁻¹ * f - 1)) := hg _
      have hcoeff : (g (c_R144 prm c⁻¹ * f - 1)).coeff 0 = 0 := by
        rw [map_sub, map_mul, map_one, hc, ← Algebra.smul_def,
          HahnSeries.coeff_sub, HahnSeries.coeff_smul, HahnSeries.coeff_one]
        simp [← hcdef, hcne, smul_eq_mul]
      exact pos_v144_of_coeff_zero hD hcoeff
    have h1 : c_R144 prm c⁻¹ * f ∈ J := J.mul_mem_left _ hfJ
    have h2 : c_R144 prm c⁻¹ * f - 1 ∈ J := hJ hmem
    have hrw : (1 : R_144 prm) = c_R144 prm c⁻¹ * f - (c_R144 prm c⁻¹ * f - 1) := by ring
    rw [hrw]
    exact J.sub_mem h1 h2

/-- `M₁ = M₁(D₁) ∩ R_144`. -/
noncomputable def M144₁ (prm : R_144.Param) : Ideal (R_144 prm) := M144of (incl144 prm)
    v144_nonneg_of_mem
/-- `M₂ = M₁(D₂) ∩ R_144`. -/
noncomputable def M144₂ (prm : R_144.Param) : Ideal (R_144 prm) := M144of (incl144₂ prm)
    v144_nonneg_of_mem₂

instance M144₁_isMaximal : (M144₁ prm).IsMaximal :=
  M144of_isMaximal _ _ (fun c => incl144_c_R144 c)

instance M144₂_isMaximal : (M144₂ prm).IsMaximal :=
  M144of_isMaximal _ _ (fun c => by
    rw [incl144₂_apply, incl144_c_R144, phi144_symm_algebraMap])

/-- An element with valuation `0` at both places is a unit of `R_144`: its inverse lies in `D₁`
and in `D₂`. -/
theorem R_144_isUnit_of_v_eq_zero {u : R_144 prm} (h1 : v144 (incl144 prm u) = 0)
    (h2 : v144 (incl144₂ prm u) = 0) : IsUnit u := by
  have hne : incl144 prm u ≠ 0 := by
    intro hz
    rw [hz, AddValuation.map_zero] at h1
    exact absurd h1.symm zero_lt_top_144.ne
  have hne2 : incl144₂ prm u ≠ 0 := by
    intro hz
    rw [hz, AddValuation.map_zero] at h2
    exact absurd h2.symm zero_lt_top_144.ne
  have key : ∀ z : F144, z ≠ 0 → v144 z = 0 → v144 z⁻¹ = 0 := by
    intro z hz hv
    have hsum : v144 z + v144 z⁻¹ = 0 := by
      rw [← AddValuation.map_mul, mul_inv_cancel₀ hz, AddValuation.map_one]
    rwa [hv, zero_add] at hsum
  have hinv1 : (incl144 prm u)⁻¹ ∈ D144₁ := by
    rw [mem_D144₁, key _ hne h1]
  have hinv2 : (incl144 prm u)⁻¹ ∈ D144₂ prm := by
    rw [mem_D144₂, map_inv₀, mem_D144₁]
    have : (phi144 prm).symm (incl144 prm u) = incl144₂ prm u := rfl
    rw [this, key _ hne2 h2]
  refine ⟨⟨u, ⟨(incl144 prm u)⁻¹, ⟨hinv1, hinv2⟩⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext (mul_inv_cancel₀ hne)
  · exact Subtype.ext (inv_mul_cancel₀ hne)

theorem M144_inf_le_jacobson : M144₁ prm ⊓ (M144₂ prm) ≤ Ring.jacobson (R_144 prm) := by
  intro r hr
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro s
  refine R_144_isUnit_of_v_eq_zero ?_ ?_
  · have hpos : (0 : WithTop ℚ) < v144 (incl144 prm (s * r)) := by
      rw [map_mul, AddValuation.map_mul]
      calc (0 : WithTop ℚ) < v144 (incl144 prm r) := hr.1
        _ ≤ v144 (incl144 prm s) + v144 (incl144 prm r) :=
          le_add_of_nonneg_left (v144_nonneg_of_mem s)
    rw [map_add, map_one]
    rw [AddValuation.map_add_eq_of_lt_left _ (by rwa [AddValuation.map_one])]
    exact AddValuation.map_one _
  · have hpos : (0 : WithTop ℚ) < v144 (incl144₂ prm (s * r)) := by
      rw [map_mul, AddValuation.map_mul]
      calc (0 : WithTop ℚ) < v144 (incl144₂ prm r) := hr.2
        _ ≤ v144 (incl144₂ prm s) + v144 (incl144₂ prm r) :=
          le_add_of_nonneg_left (v144_nonneg_of_mem₂ s)
    rw [map_add, map_one]
    rw [AddValuation.map_add_eq_of_lt_left _ (by rwa [AddValuation.map_one])]
    exact AddValuation.map_one _

/-- DART's recorded subset `Zero divisors = {0}` — `R_144` is a domain. -/
@[dart_ring_fact]
theorem R_144_zeroDivisors_eq : zeroDivisors (R_144 prm) = {0} := by
  dsimp [zeroDivisors]
  simp

/-- DART's recorded subset `Idempotents = {0,1}` — `R_144` is a domain. -/
@[dart_ring_fact]
theorem R_144_idempotents_eq : idempotents (R_144 prm) = {0, 1} := by
  dsimp [idempotents]
  ext r
  simp [IsIdempotentElem.iff_eq_zero_or_one]

/-- DART's recorded subset `Nilpotents = {0}` — `R_144` is a domain, hence reduced. -/
@[dart_ring_fact]
theorem R_144_nilpotents_eq : nilpotents (R_144 prm) = {0} := by
  dsimp [nilpotents]
  ext r
  simp [isNilpotent_iff_eq_zero]

/-- DART's recorded subsets `Left socle = Right socle = {0}`: `R_144` is a commutative domain
carrying a nonzero nonunit (`x`), so it has no minimal ideals at all. -/
@[dart_ring_fact]
theorem R_144_socle_eq : Ring.socle (R_144 prm) = ⊥ :=
  socle_eq_bot_of_not_mul_eq_one x_R144_ne_zero
    (fun r hr => R_144_x_not_isUnit (isUnit_iff_exists_inv'.mpr ⟨r, hr⟩))

/-- DART's recorded subsets `Left singular ideal = Right singular ideal = {0}`: `R_144` is a
domain, hence reduced, hence nonsingular. -/
@[dart_ring_fact]
theorem R_144_singularIdeal_eq : singularIdeal (R_144 prm) = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp (isLeftNonsingular_of_isReduced inferInstance)

/-- **DART's `SUBSET_000001` for `RING_000144`**: `R_144` is semilocal with exactly the two
maximal ideals `M144₁`, `M144₂` (`vᵢ f > 0`), so its Jacobson radical is their intersection. -/
@[dart_ring_fact]
theorem R_144_jacobson_eq : Ring.jacobson (R_144 prm) = M144₁ prm ⊓ (M144₂ prm) :=
  le_antisymm
    (le_inf (Ring.jacobson_le_of_isMaximal (M144₁ prm)) (Ring.jacobson_le_of_isMaximal (M144₂ prm)))
    M144_inf_le_jacobson

/-- `R_144` has exactly the two maximal ideals `M₁, M₂` (`J = M₁ ∩ M₂`): its units are the
elements outside both. -/
theorem R_144_mem_units_iff (x : R_144 prm) : x ∈ units (R_144 prm) ↔ x ∉ M144₁ prm ∧ x ∉
    M144₂ prm :=
  isUnit_iff_notMem_of_jacobson_eq_inf R_144_jacobson_eq

/-- `units (R_144 prm)` as a set (`R_144_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_144_units_eq :
    (units (R_144 prm) : Set (R_144 prm)) = {x : R_144 prm | x ∉ M144₁ prm ∧ x ∉ M144₂ prm} :=
  Set.ext fun y => R_144_mem_units_iff (x := y)

end DartLean
