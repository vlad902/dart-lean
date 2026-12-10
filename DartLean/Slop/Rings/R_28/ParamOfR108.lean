module

public import DartLean.Slop.Rings.R_28.Def
public import DartLean.Slop.Rings.R_108.Def
public import DartLean.Slop.Rings.R_108.Properties

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000108` is a member of the `RING_000028` family

Kolchin's universal differential field `(k, D)` is a field (hence a simple ring) of characteristic
`0` and `D` is non-inner (`k` is commutative and `D ≠ 0`), so `k[y; D]` is a member of the
`R_28.Param` family; `R_28 (paramOfR108 p) = R_108 p` holds by `rfl`.  Hence R_108's
facts transfer. -/

/-- The `R_28.Param` underlying a `R_108.Param`. -/
noncomputable def R_28.paramOfR108 (p : R_108.Param.{u}) : R_28.Param.{u} where
  k := p.k
  ring := inferInstance
  algebra := inferInstance
  d := p.D
  not_inner := by
    obtain ⟨ξ, hξ⟩ := p.exists_D_ne_zero
    exact RingDerivation.not_isInner_of_apply_ne_zero hξ
  dSimple := R_28.dSimple_of_isSimpleRing _

theorem R_28_paramOfR108_eq (p : R_108.Param.{u}) : R_28 (R_28.paramOfR108 p) = R_108 p := rfl

theorem P_147_left_R_28_paramOfR108 (p : R_108.Param.{u}) :
    P_147.left (R_28 (R_28.paramOfR108 p)) := P_147_left_R_108 p

theorem P_147_right_R_28_paramOfR108 (p : R_108.Param.{u}) :
    P_147.right (R_28 (R_28.paramOfR108 p)) := P_147_right_R_108 p

theorem P_65_left_R_28_paramOfR108 (p : R_108.Param.{u}) :
    P_65.left (R_28 (R_28.paramOfR108 p)) := P_65_left_R_108 p

theorem P_65_right_R_28_paramOfR108 (p : R_108.Param.{u}) :
    P_65.right (R_28 (R_28.paramOfR108 p)) := P_65_right_R_108 p

theorem P_163_R_28_paramOfR108 (p : R_108.Param.{u}) :
    P_163 (R_28 (R_28.paramOfR108 p)) := P_163_R_108 p

end DartLean
