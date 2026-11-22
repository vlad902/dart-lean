module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Rings.R_91.Def
public import DartLean.Slop.RingProperties.P_136.Def
public import DartLean.Slop.Excellence.FieldExcellent
public import DartLean.RingProperties.P_149.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingTheorems.T_267
public import DartLean.Slop.Rings.R_91.P_111

@[expose] public section

/-! # `R_91`: ring-property facts

Proofs of `P_m` facts about `R_91` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `PROP_000070` (hereditary) for `RING_000091`, `ℝ[x,y]/(x²+y²−1)`

The ring of real trigonometric functions is a Dedekind domain (`R_91_isDedekindDomain`), and over
a Dedekind domain every ideal is projective (`T_267Aux.projective_of_isDedekindDomain`: an ideal
is torsion-free hence flat, and finitely presented, so projective).  `R_91` is commutative, so
the right-hand cell follows. -/

@[dart_ring_property]
theorem P_70_left_R_91 : P_70.left R_91 :=
  fun I ↦ T_267Aux.projective_of_isDedekindDomain I

@[dart_ring_property]
theorem P_70_right_R_91 : P_70.right R_91 :=
  RingProperty.right_of_isMulCommutative ⟨⟨mul_comm⟩⟩ P_70_left_R_91

end

section

/-- `ℝ[x, y]/(x² + y² − 1)` is a Jacobson ring: a quotient of the finitely generated
`ℝ`-algebra `ℝ[x, y]`. -/
@[dart_ring_property]
theorem P_125_R_91 : P_125 R_91 := by
  dsimp [P_125, R_91]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  infer_instance

end

section

noncomputable instance R_91_algebraReal : Algebra ℝ R_91 :=
  inferInstanceAs (Algebra ℝ (MvPolynomial (Fin 2) ℝ ⧸ I_91))

instance R_91_finiteType : Algebra.FiniteType ℝ R_91 :=
  inferInstanceAs (Algebra.FiniteType ℝ (MvPolynomial (Fin 2) ℝ ⧸ I_91))

/-- `ℝ[x, y]/(x² + y² − 1)` is excellent: it is a finitely generated algebra over a field, hence
a G-ring (Stacks 07PV), J-2 (Stacks 07QU) and universally catenary. -/
@[dart_ring_property]
theorem P_136_R_91 : P_136 R_91 := by
  dsimp [P_136, R_91]
  exact ⟨⟨⟨mul_comm⟩⟩, ⟨isGrothendieckRing_of_finiteType_field R_91 R_91_finiteType,
    isJ2_of_finiteType_field R_91 R_91_finiteType⟩,
    isUniversallyCatenaryRing_of_finiteType_field R_91 R_91_finiteType⟩

end

section

/-- `ℝ[x, y]/(x² + y² − 1)` contains a copy of `ℝ` (the constants inject, as evaluation at
`(0, 1)` retracts them), so it is uncountable. -/
@[dart_ring_property]
theorem not_P_149_R_91 : ¬ P_149 R_91 := by
  dsimp [P_149]
  exact R_91_not_countable

end

end DartLean
