module

public import DartLean.Slop.Excellence.FieldExcellentP136
public import DartLean.Slop.Rings.R_132.Def

@[expose] public section

/-! # `R_132`: ring-property facts

Proofs of `P_m` facts about `R_132` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

universe u

noncomputable instance A_132_algebraF (prm : R_132.Param.{u}) : Algebra prm.F (A_132 prm) :=
  inferInstanceAs (Algebra prm.F (R_132Poly prm ⧸ Ideal.span {f_132 prm}))

instance A_132_finiteType (prm : R_132.Param.{u}) : Algebra.FiniteType prm.F (A_132 prm) :=
  inferInstanceAs (Algebra.FiniteType prm.F (R_132Poly prm ⧸ Ideal.span {f_132 prm}))

/-- Samuel's ring is excellent: it is the localization of `F[x, y, z]/(x² + y³ + z⁷)` — a
finitely generated algebra over the field `F` — at the maximal ideal `(x, y, z)`
(`P_136_of_isLocalization_of_finiteType_field`). -/
@[dart_ring_property]
theorem P_136_R_132 (prm : R_132.Param.{u}) : P_136 (R_132 prm) :=
  P_136_of_isLocalization_of_finiteType_field (A_132 prm) (A_132_finiteType prm)
    (m_132 prm).primeCompl (Localization.AtPrime (m_132 prm))

end

end DartLean
