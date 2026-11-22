module

public import DartLean.Slop.Rings.R_101119.NotV
public import DartLean.Slop.Rings.R_101119.Def

@[expose] public section

/-! # `R_101119`: ring-property facts

* `not_P_75_left_R_101119`: `R_108^ℕ/𝒰` is not a left V-ring
  (`R_101119.not_P_75_left`).
* `not_P_75_right_R_101119`: nor a right V-ring. `T = R_108 prm` is anti-isomorphic to itself
  (`a ↦ a`, `y ↦ −y`), and `(T^ℕ/𝒰)ᵒᵖ ≅ (Tᵒᵖ)^ℕ/𝒰 ≅ T^ℕ/𝒰` (`R_101119.opEquiv`). -/

namespace DartLean

universe u

namespace R_101119

/-- `T ≅ Tᵒᵖ` for `T = R_108 prm` (`a ↦ a`, `y ↦ −y`). -/
noncomputable def tOpEquiv (prm : R_108.Param.{u}) : R_108 prm ≃+* (R_108 prm)ᵐᵒᵖ :=
  (DiffPoly.equivOrePoly prm.D).trans ((OrePoly.DiffPCI.antiEquiv _).trans
    (RingEquiv.op (DiffPoly.equivOrePoly prm.D).symm))

/-- `(T^ℕ/𝒰)ᵒᵖ ≅ T^ℕ/𝒰`, coordinatewise through `T ≅ Tᵒᵖ`. -/
noncomputable def germOpEquiv (prm : R_108.Param.{u}) (l : Filter ℕ) :
    (l.Germ (R_108 prm))ᵐᵒᵖ ≃+* l.Germ (R_108 prm) where
  toFun a := Filter.Germ.map (fun x => (tOpEquiv prm).symm (MulOpposite.op x)) a.unop
  invFun g := MulOpposite.op (Filter.Germ.map (fun y => ((tOpEquiv prm) y).unop) g)
  left_inv a := by
    induction a using MulOpposite.rec' with | _ a => ?_
    induction a using Filter.Germ.inductionOn with | _ f => ?_
    refine congrArg MulOpposite.op (congrArg _ (funext fun n => ?_))
    simp
  right_inv g := by
    induction g using Filter.Germ.inductionOn with | _ f => ?_
    refine congrArg _ (funext fun n => ?_)
    simp
  map_mul' a b := by
    induction a using MulOpposite.rec' with | _ a => ?_
    induction b using MulOpposite.rec' with | _ b => ?_
    induction a using Filter.Germ.inductionOn with | _ f => ?_
    induction b using Filter.Germ.inductionOn with | _ g => ?_
    refine congrArg _ (funext fun n => ?_)
    simp
  map_add' a b := by
    induction a using MulOpposite.rec' with | _ a => ?_
    induction b using MulOpposite.rec' with | _ b => ?_
    induction a using Filter.Germ.inductionOn with | _ f => ?_
    induction b using Filter.Germ.inductionOn with | _ g => ?_
    refine congrArg _ (funext fun n => ?_)
    simp

end R_101119

variable (p : R_101119.Param.{u})

/-- **`R_101119` is not a left V-ring** (`PROP_000075`, left). -/
theorem not_P_75_left_R_101119 : ¬ P_75.left (R_101119 p) :=
  R_101119.not_P_75_left p.prm p.𝒰 p.free

/-- **`R_101119` is not a right V-ring** (`PROP_000075`, right). -/
theorem not_P_75_right_R_101119 : ¬ P_75.right (R_101119 p) := fun h =>
  not_P_75_left_R_101119 p (P_75.well_defined (R_101119.germOpEquiv p.prm p.𝒰) h)

end DartLean
