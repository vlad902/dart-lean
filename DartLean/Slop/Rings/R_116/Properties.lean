module

public import DartLean.Slop.Rings.R_116.Def
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Excellence.FieldExcellentP136
public import DartLean.Slop.RingProperties.P_27.Meta
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_7.Properties
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Annihilators.Singular

@[expose] public section

/-! # `R_116`: ring-property facts

Proofs of `P_m` facts about `R_116` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_116 : P_1 R_116 := by
  dsimp [P_1, R_116]
  infer_instance

end

section

open MvPolynomial in
/-- `RING_000116` does **not** have stable range 1 (`PROP_000027`): `ℚ[z]` is an image of
`ℚ[x,y,z]/(xz,yz)` (send `x, y ↦ 0`), stable range 1 passes to quotients (`MP_4_P_27`), and `ℚ[X]`
lacks it (`not_P_27_R_7`). -/
@[dart_ring_property]
theorem not_P_27_R_116 : ¬ P_27 R_116 := fun h => by
  let g : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Polynomial ℚ := aeval ![0, 0, Polynomial.X]
  have hker : I_116 ≤ RingHom.ker (g : MvPolynomial (Fin 3) ℚ →+* Polynomial ℚ) := by
    rw [I_116, Ideal.span_le]
    intro a ha
    rcases ha with rfl | rfl <;> simp [g]
  have himg : ImageOf R_7 R_116 :=
    ⟨Ideal.Quotient.lift I_116 (g : MvPolynomial (Fin 3) ℚ →+* Polynomial ℚ)
        fun _ ha => hker ha, fun p => ⟨Ideal.Quotient.mk I_116
          (Polynomial.aeval (X 2 : MvPolynomial (Fin 3) ℚ) p), by
        change g _ = _
        rw [← Polynomial.aeval_algHom_apply]
        simp [g]⟩⟩
  exact not_P_27_R_7 (himg.left_of_MP_4 MP_4_P_27 h)

end

section

/-- `ℚ[x, y, z]/(xz, yz)` is Noetherian on the left: a quotient of `ℚ[x, y, z]`. -/
@[dart_ring_property]
theorem P_64_left_R_116 : P_64.left R_116 := by
  dsimp [P_64, RingProperty.left]
  exact inferInstance

/-- `ℚ[x, y, z]/(xz, yz)` is Noetherian on the right: it is commutative. -/
@[dart_ring_property]
theorem P_64_right_R_116 : P_64.right R_116 :=
  P_64.well_defined (RingEquiv.toOpposite R_116) P_64_left_R_116

end

section

/-- `ℚ[x, y, z]/(xz, yz)` is a Jacobson ring: a finitely generated algebra over a field. -/
@[dart_ring_property]
theorem P_125_R_116 : P_125 R_116 := by
  dsimp [P_125, R_116]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  infer_instance

end

section

/-- `ℚ[x, y, z]/(xz, yz)` is excellent: a finitely generated algebra over a field
(`P_136_of_finiteType_field`). -/
@[dart_ring_property]
theorem P_136_R_116 : P_136 R_116 :=
  P_136_of_finiteType_field R_116 R_116_finiteType

end

/-- **`PROP_000073` (nonsingular) for `RING_000116`**, on the left. -/
@[dart_ring_property]
theorem P_73_left_R_116 : P_73.left R_116 :=
  isLeftNonsingular_of_isReduced inferInstance

end DartLean
