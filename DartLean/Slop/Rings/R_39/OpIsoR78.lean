module

public import DartLean.Slop.Rings.R_39.Basic
public import DartLean.Slop.Rings.R_78.Def

@[expose] public section

namespace DartLean

variable {prm : R_39.Param}

/-! # `RING_000039ᵐᵒᵖ ≅ RING_000078`

Chase's ring `R_39 = [[S/I, S/I], [0, S]]` and Page's ring `R_78 = [[Q, Q/M], [0, Q/M]]` are built
over the same `S = Q = ∏F₂` and the same ideal `I = M = I_39`.  Transposing a matrix turns the
first into the second with the factors reversed:
`op [[a, n], [0, b]] ↦ [[b, n], [0, a]]`.  So every left-hand fact about `R_78` is a right-hand
fact about `R_39`. -/

open MulOpposite

namespace R_39

/-- The transpose map `R_39ᵐᵒᵖ → R_78`. -/
noncomputable def toR78 (x : (R_39 prm)ᵐᵒᵖ) : (R_78 prm) :=
  mk78 x.unop.fst.2 x.unop.fst.1 (R_78N.of x.unop.entry)

/-- The transpose map `R_78 → R_39ᵐᵒᵖ`. -/
noncomputable def ofR78 (y : (R_78 prm)) : (R_39 prm)ᵐᵒᵖ :=
  op (mk y.fst.2 y.fst.1 (R_78N.val y.snd.val))

theorem toR78_op_mk (a : (A_39 prm)) (b : S_39) (n : (A_39 prm)) :
    toR78 (op (mk a b n)) = mk78 b a (R_78N.of n) := by
  simp [toR78]

/-- **`R_39ᵐᵒᵖ ≃+* R_78`**, by transposition. -/
noncomputable def opEquivR78 : (R_39 prm)ᵐᵒᵖ ≃+* (R_78 prm) where
  toFun := toR78
  invFun := ofR78
  left_inv x := by
    induction x using MulOpposite.rec' with | _ x => ?_
    obtain ⟨a, b, n, rfl⟩ := exists_mk x
    simp [toR78, ofR78]
  right_inv y := by
    rw [← mk78_fst_snd y]
    simp only [ofR78, mk78_fst, mk78_snd_val, toR78_op_mk]
    rfl
  map_mul' x y := by
    induction x using MulOpposite.rec' with | _ x => ?_
    induction y using MulOpposite.rec' with | _ y => ?_
    obtain ⟨a, b, n, rfl⟩ := exists_mk x
    obtain ⟨a', b', n', rfl⟩ := exists_mk y
    rw [← op_mul, mk_mul_mk, toR78_op_mk, toR78_op_mk, toR78_op_mk, mk78_mul_mk78, mk78_eq_iff]
    refine ⟨mul_comm _ _, mul_comm _ _, ?_⟩
    change a' * n + res prm b * n' = (Ideal.Quotient.mk (I_39 prm) b * n' : (A_39 prm)) + a' * n
    rw [add_comm]; rfl
  map_add' x y := by
    induction x using MulOpposite.rec' with | _ x => ?_
    induction y using MulOpposite.rec' with | _ y => ?_
    obtain ⟨a, b, n, rfl⟩ := exists_mk x
    obtain ⟨a', b', n', rfl⟩ := exists_mk y
    rw [← op_add]
    have : mk a b n + mk a' b' n' = mk (a + a') (b + b') (n + n') :=
      Triangular.mk_add_mk (N := (R_39N prm)) a a' b b' (R_39N.of n) (R_39N.of n')
    rw [this, toR78_op_mk, toR78_op_mk, toR78_op_mk, mk78_add]
    rfl

end R_39

end DartLean
