module

public import DartLean.Slop.Rings.R_39.Def
public import DartLean.Slop.Rings.R_39.P_generated
public import DartLean.Slop.ChainConditions.CompositionLengthOp
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.KrullDimZeroNilpotent

@[expose] public section

namespace DartLean

section

variable {prm : R_39.Param}

namespace R_39

/-- The diagonal `A ⊕ S = (S/I) × S` of Chase's triangular ring is **Boolean**, hence von Neumann
regular: both factors are quotients of `S = ∏_{i=1}^∞ 𝔽₂`. -/
theorem diag_vonNeumannRegular (p : (A_39 prm) × S_39) : ∃ q : (A_39 prm) × S_39, p = p * p * q :=
  ⟨1, by rw [mul_one]; exact (Prod.ext (DartLean.A_39_boolean p.1) (DartLean.S_39_boolean p.2)).symm⟩

end R_39

end

section

open Filter Cardinal

variable {prm : R_39.Param}

/-- **DART's recorded cardinality `𝔠` for `RING_000039`.** -/
@[dart_ring_fact]
theorem R_39_card_eq (prm : R_39.Param) : Cardinal.mk (R_39 prm) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · have h : Cardinal.mk (R_39 prm) = Cardinal.mk (A_39 prm) * Cardinal.mk S_39 * Cardinal.mk (A_39 prm) := by
      rw [show ((R_39 prm) : Type) = (((A_39 prm) × S_39) × (R_39N prm)) from rfl, Cardinal.mk_prod,
        Cardinal.mk_prod]
      simp [R_39N]
    rw [h, S_39_card_eq]
    calc Cardinal.mk (A_39 prm) * Cardinal.continuum * Cardinal.mk (A_39 prm)
        ≤ Cardinal.continuum * Cardinal.continuum * Cardinal.continuum := by
          gcongr <;> exact A_39_card_le
      _ = Cardinal.continuum := by
          rw [Cardinal.mul_eq_self Cardinal.aleph0_le_continuum,
            Cardinal.mul_eq_self Cardinal.aleph0_le_continuum]
  · have hinj : Function.Injective (fun b : S_39 => Triangular.mk (0 : (A_39 prm)) b (0 : (R_39N prm))) := by
      intro b b' h
      exact (Triangular.mk_eq_mk_iff.mp h).2.1
    calc Cardinal.continuum = Cardinal.mk S_39 := S_39_card_eq.symm
      _ ≤ Cardinal.mk (R_39 prm) := Cardinal.mk_le_of_injective hinj

end

end DartLean
