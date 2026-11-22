module

public import DartLean.Slop.Rings.R_65.Def
public import DartLean.Slop.Excellence.LocalizationExcellent
public import DartLean.RingProperties.P_8.Def

@[expose] public section

/-! # `R_65`: ring-property facts

Proofs of `P_m` facts about `R_65` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

@[dart_ring_property]
theorem P_1_R_65 : P_1 R_65 := by
  dsimp [P_1, R_65]
  infer_instance

end

section

noncomputable instance R_65_algebra : Algebra R_89 R_65 := by unfold R_65; infer_instance

instance R_65_isLocalization : IsLocalization.AtPrime R_65 m_89 := by unfold R_65; infer_instance

/-- `ℚ[x, y]_{(x,y)}/(x² − y³)` is universally Japanese: DART's reason is "polynomial ring over a
universally Japanese ring".  It is the localization of `R_89 = ℚ[t², t³]` at the cusp, `R_89` is a
finitely generated algebra over a field (hence a G-ring which is J-2), and both conditions pass to
localizations; Stacks 07QV then gives N-2 for every finite-type domain over it. -/
@[dart_ring_property]
theorem P_139_R_65 : P_139 R_65 :=
  P_139_of_isLocalization R_89
    (isGrothendieckRing_of_finiteType_field R_89 R_89_finiteType)
    (isJ2_of_finiteType_field R_89 R_89_finiteType) m_89.primeCompl R_65

end

section

/-- `R_65` is countable: every element is a fraction `a/s` with `a, s` in the countable ring
`ℚ[t², t³]`. -/
@[dart_ring_property]
theorem P_149_R_65 : P_149 R_65 := by
  dsimp [P_149]
  exact R_65_countable

end

/-- **`PROP_000008` (domain) for `RING_000065`**. -/
@[dart_ring_property]
theorem P_8_R_65 : P_8 R_65 :=
  (inferInstance : IsDomain R_65)

end DartLean
