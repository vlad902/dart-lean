module

public import DartLean.Slop.Rings.R_188.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace DartLean

/-! # `RING_000188`: units of `ℚG` via finite stages

`G` is locally finite (`R_188.locallyFinite`), so every element of `ℚG` lives in the group
algebra `ℚ[H]` of a finite subgroup `H`.  On such a stage, `y ∈ k[H]` acts on `k[H] ≅ k^H` by
left multiplication with matrix `R_188.regMatrix y`, entries `y(g h⁻¹)` (row `g`, column `h`).

* `R_188.regMatrix_mulVec`: the matrix really is left multiplication.
* `R_188.regMatrix_mul`, `R_188.regMatrix_one`, `R_188.regMatrix_injective`: a faithful unital
  representation.
* `R_188.isUnit_iff_det_regMatrix_ne_zero`: in `k[H]` (`H` finite), `y` is a unit iff its left
  regular determinant is nonzero.
* `R_188.isUnit_iff_exists_stage`: in `k[G]` for locally finite `G`, `x` is a unit iff, for some
  finite subgroup `H` containing its support, the determinant of `x` on `k[H]` is nonzero.
-/

namespace R_188

open MonoidAlgebra

universe u v

section Regular

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- The **left regular matrix** of `y ∈ k[G]`, `G` finite: entry `(g, h)` is `y(g h⁻¹)`, i.e. the
matrix of `v ↦ y * v` on `k[G]` in the basis of group elements. -/
def regMatrix (y : MonoidAlgebra k G) : Matrix G G k :=
  Matrix.of fun g h => y.coeff (g * h⁻¹)

theorem regMatrix_apply (y : MonoidAlgebra k G) (g h : G) :
    regMatrix y g h = y.coeff (g * h⁻¹) := rfl

/-- `regMatrix y` is left multiplication by `y` in coordinates. -/
theorem regMatrix_mulVec [Fintype G] (y : MonoidAlgebra k G) (v : G → k) :
    (regMatrix y).mulVec v = ⇑(y * ofCoeff (Finsupp.equivFunOnFinite.symm v)).coeff := by
  classical
  ext g
  rw [Finsupp.equivFunOnFinite_symm_eq_sum, ofCoeff_sum, Finset.mul_sum, coeff_sum,
    Finsupp.finsetSum_apply]
  simp [Matrix.mulVec, dotProduct, regMatrix_apply, ofCoeff_single, mul_comm]

theorem regMatrix_mulVec_coeff [Fintype G] (y z : MonoidAlgebra k G) :
    (regMatrix y).mulVec ⇑z.coeff = ⇑(y * z).coeff := by
  rw [regMatrix_mulVec, Finsupp.equivFunOnFinite_symm_coe, ofCoeff_coeff]

theorem regMatrix_mul [Fintype G] (y z : MonoidAlgebra k G) :
    regMatrix (y * z) = regMatrix y * regMatrix z := by
  classical
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_mul, LinearMap.comp_apply]
  simp only [Matrix.mulVecLin_apply]
  rw [regMatrix_mulVec z, regMatrix_mulVec_coeff, regMatrix_mulVec, mul_assoc]

theorem regMatrix_one [DecidableEq G] : regMatrix (1 : MonoidAlgebra k G) = 1 := by
  ext g h
  rw [regMatrix_apply, one_def, coeff_single, Finsupp.single_apply, Matrix.one_apply]
  simp [eq_comm, mul_inv_eq_one]

theorem regMatrix_injective : Function.Injective (regMatrix (k := k) (G := G)) := by
  intro y z e
  ext g
  simpa [regMatrix_apply] using congrFun (congrFun e g) 1

/-- **Unit test on a finite stage**: `y ∈ k[G]`, `G` finite, is a unit iff the determinant of
its left regular matrix is nonzero. -/
theorem isUnit_iff_det_regMatrix_ne_zero [Fintype G] [DecidableEq G] (y : MonoidAlgebra k G) :
    IsUnit y ↔ (regMatrix y).det ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h : regMatrix (u : MonoidAlgebra k G) * regMatrix (↑u⁻¹ : MonoidAlgebra k G) = 1 := by
      rw [← regMatrix_mul, Units.mul_inv, regMatrix_one]
    have := Matrix.det_mul (regMatrix (u : MonoidAlgebra k G)) (regMatrix (↑u⁻¹ : MonoidAlgebra k G))
    rw [h, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this.symm
  · intro hdet
    have hU : IsUnit (regMatrix y) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit
    obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hU ⇑(1 : MonoidAlgebra k G).coeff
    set z : MonoidAlgebra k G := ofCoeff (Finsupp.equivFunOnFinite.symm v)
    have hyz : y * z = 1 := by
      rw [regMatrix_mulVec] at hv
      ext g
      exact congrFun hv g
    have hzy : z * y = 1 := by
      apply regMatrix_injective
      have h1 : regMatrix y * regMatrix z = 1 := by rw [← regMatrix_mul, hyz, regMatrix_one]
      rw [regMatrix_mul, mul_eq_one_comm.mp h1, regMatrix_one]
    exact ⟨⟨y, z, hyz, hzy⟩, rfl⟩

end Regular

section Stage

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- `x ∈ k[G]` **lives on the stage `H`**: its support lies in the subgroup `H`. -/
def supportIn (H : Subgroup G) (x : MonoidAlgebra k G) : Prop :=
  (x.coeff.support : Set G) ⊆ H

/-- The **restriction** of `x ∈ k[G]` to `k[H]`: coefficients outside `H` are dropped. -/
noncomputable def stageRestrict (H : Subgroup G) (x : MonoidAlgebra k G) : MonoidAlgebra k H :=
  comapDomain Subtype.val Subtype.val_injective x

/-- The **left regular determinant of `x` on the finite stage `H`**: the determinant of the
`H × H` matrix with entries `x(g h⁻¹)` (`g, h ∈ H`), i.e. of left multiplication by (the
restriction to `H` of) `x` on `k[H]`. -/
noncomputable def regDet (H : Subgroup G) (hH : Finite H) (x : MonoidAlgebra k G) : k :=
  letI := Fintype.ofFinite H
  letI := Classical.decEq H
  (regMatrix (stageRestrict H x)).det

theorem regDet_eq (H : Subgroup G) (hH : Finite H) [Fintype H] [DecidableEq H]
    (x : MonoidAlgebra k G) : regDet H hH x = (regMatrix (stageRestrict H x)).det := by
  unfold regDet
  congr!

theorem stageRestrict_coeff (H : Subgroup G) (x : MonoidAlgebra k G) (g : H) :
    (stageRestrict H x).coeff g = x.coeff g := by
  simp [stageRestrict]

theorem regMatrix_stageRestrict_apply (H : Subgroup G) (x : MonoidAlgebra k G)
    (g h : H) : regMatrix (stageRestrict H x) g h = x.coeff ((g : G) * (h : G)⁻¹) := by
  rw [regMatrix_apply, stageRestrict_coeff]; rfl

theorem mapDomain_stageRestrict {H : Subgroup G} {x : MonoidAlgebra k G}
    (hx : supportIn H x) :
    mapDomainRingHom k H.subtype (stageRestrict H x) = x := by
  refine mapDomain_comapDomain ?_ _
  intro g hg
  exact ⟨⟨g, hx hg⟩, rfl⟩

theorem mapDomainRingHom_subtype_injective (H : Subgroup G) :
    Function.Injective (mapDomainRingHom k H.subtype) :=
  mapDomain_injective Subtype.val_injective

/-- **Units of `k[G]`, `G` locally finite**: `x` is a unit iff it lives on some finite subgroup
`H` on which its left regular determinant is nonzero. -/
theorem isUnit_iff_exists_stage
    (hG : ∀ s : Finset G, ∃ F : Subgroup G, Finite F ∧ (s : Set G) ⊆ F)
    (x : MonoidAlgebra k G) :
    IsUnit x ↔ ∃ (H : Subgroup G) (hH : Finite H), supportIn H x ∧ regDet H hH x ≠ 0 := by
  classical
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨H, hH, hs⟩ := hG ((u : MonoidAlgebra k G).coeff.support ∪
      (↑u⁻¹ : MonoidAlgebra k G).coeff.support)
    have hx : supportIn H (u : MonoidAlgebra k G) := fun g hg =>
      hs (by simp only [Finset.coe_union]; exact Or.inl hg)
    have hz : supportIn H (↑u⁻¹ : MonoidAlgebra k G) := fun g hg =>
      hs (by simp only [Finset.coe_union]; exact Or.inr hg)
    refine ⟨H, hH, hx, ?_⟩
    let := Fintype.ofFinite H
    rw [regDet_eq, ← isUnit_iff_det_regMatrix_ne_zero]
    have inj := mapDomainRingHom_subtype_injective (k := k) H
    refine ⟨⟨stageRestrict H (u : MonoidAlgebra k G), stageRestrict H (↑u⁻¹ : MonoidAlgebra k G),
      inj ?_, inj ?_⟩, rfl⟩
    · rw [map_mul, map_one, mapDomain_stageRestrict hx, mapDomain_stageRestrict hz, Units.mul_inv]
    · rw [map_mul, map_one, mapDomain_stageRestrict hx, mapDomain_stageRestrict hz, Units.inv_mul]
  · rintro ⟨H, hH, hx, hdet⟩
    let := Fintype.ofFinite H
    rw [regDet_eq, ← isUnit_iff_det_regMatrix_ne_zero] at hdet
    rw [← mapDomain_stageRestrict hx]
    exact hdet.map _

end Stage

/-- `x ∈ R_188 prm = ℚG` **lives on the stage `H`**: its support lies in the subgroup `H` of `G`. -/
def stageContains (prm : R_188.Param.{u}) (H : Subgroup (R_188.G prm)) (x : R_188 prm) : Prop :=
  (x.coeff.support : Set (R_188.G prm)) ⊆ H

/-- The **left regular determinant of `x ∈ ℚG` on a finite subgroup `H`**: the determinant of
the `H × H` rational matrix with entry `x(g h⁻¹)` in row `g`, column `h` — the matrix of left
multiplication by `x` (restricted to `H`) on `ℚ[H]` in the basis of group elements. -/
noncomputable def stageDet (prm : R_188.Param.{u}) (H : Subgroup (R_188.G prm)) (hH : Finite H)
    (x : R_188 prm) : ℚ :=
  letI := Fintype.ofFinite H
  letI := Classical.decEq H
  (Matrix.of fun g h : H => x.coeff ((g : R_188.G prm) * (h : R_188.G prm)⁻¹)).det

theorem stageDet_eq_regDet (prm : R_188.Param.{u}) (H : Subgroup (R_188.G prm)) (hH : Finite H)
    (x : R_188 prm) : stageDet prm H hH x = regDet (k := ℚ) H hH x := by
  unfold stageDet regDet
  rfl

/-- **Units of `R_188`**: `x` is a unit iff it lives on a finite subgroup `H` of the locally
finite group `G` on which its left regular determinant is nonzero. -/
theorem isUnit_iff (prm : R_188.Param.{u}) (x : R_188 prm) :
    IsUnit x ↔ ∃ (H : Subgroup (R_188.G prm)) (hH : Finite H),
      stageContains prm H x ∧ stageDet prm H hH x ≠ 0 := by
  simp only [stageDet_eq_regDet]
  exact isUnit_iff_exists_stage (k := ℚ) (locallyFinite prm) x

end R_188

end DartLean
