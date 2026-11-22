module

public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Idealization.SkewSquareZero

@[expose] public section

namespace DartLean

namespace SkewSquareZero

/-! # Composition length of `Dual k` and `(Dual k)ᵐᵒᵖ`

Reusable theory for DaRT's `DIM_000002` (composition length) on `RING_000038` and its relatives.

Split from `DartLean/Slop/Idealization/SkewSquareZero.lean` on purpose, not for convenience: this file imports
`CompositionLength.lean`, which sits *above* the property/theorem layer (it pulls in nine `P_*`
definitions and seven `T_*` logic-rule theorems).  `SkewSquareZero.lean` is imported by the
`Def.lean` of `RING_000038`, `RING_000040` and `RING_000110`, and ring definitions must not depend
on ring theorems.  The underlying ideal-lattice facts this builds on — `op_ideal_cases`,
`ideal_eq_subIdeal_or_top`, `isAtom_opRad`, `isCoatom_subIdealTop`, `range_subIdeal_eq_Iic` — are
therefore kept in `SkewSquareZero.lean`, and only the lengths live here.

* `length_op_dual_eq_two` — `(Dual k)ᵐᵒᵖ` has composition length exactly `2` over itself, for
  *any* field `k` and twist: it has exactly three left ideals (`op_ideal_cases`), forming the
  chain `⊥ ⊂ opRad ⊂ ⊤`.
* `length_dual_eq` — `Dual k` has composition length exactly `[k : φ(k)] + 1` over itself,
  *provided* `[k : φ(k)] < ∞`: its left ideals are `⊤` together with the `φ(k)`-subspaces of `k`
  (`ideal_eq_subIdeal_or_top`, the left-module analogue of `op_ideal_cases`), so the chain
  `⊥ ⊂ subIdeal V₁ ⊂ ⋯ ⊂ subIdeal ⊤ ⊂ ⊤` has length `[k : φ(k)] + 1`.
-/

section Field

variable {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℕ) k]

/-! ### `(Dual k)ᵐᵒᵖ`: composition length `2` -/

/-- **`(Dual k)ᵐᵒᵖ` has composition length `2` over itself, for any field `k` and any twist.**
`k[x; φ]/(x²)`'s left composition length is `2`: the chain `0 ⊂ (x) ⊂ R`. -/
theorem length_op_dual_eq_two : Module.length ((Dual k)ᵐᵒᵖ) ((Dual k)ᵐᵒᵖ) = 2 := by
  rw [length_eq_add_submodule (opRad : Ideal ((Dual k)ᵐᵒᵖ)),
    length_eq_one_of_isAtom isAtom_opRad,
    Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr isCoatom_opRad)]
  decide

/-! ### `Dual k`: composition length `[k : φ(k)] + 1`

The left-module analogue of `op_ideal_cases`: every left ideal of `Dual k` is `subIdeal V` for
some `k`-submodule `V` of `Twist k`, or `⊤`. -/

/-- **The length of `Twist k` over `k` equals the length of `subIdeal ⊤` over `Dual k`**: their
submodule lattices are order-isomorphic, since `subIdeal` is an order embedding whose range is
exactly the ideals below `subIdeal ⊤` (`range_subIdeal_eq_Iic`). -/
theorem length_twist_eq_length_subIdealTop :
    Module.length k (Twist k)
      = Module.length (Dual k) (subIdeal (⊤ : Submodule k (Twist k)) : Ideal (Dual k)) := by
  rw [Module.length_submodule]
  apply WithBot.coe_injective
  rw [Module.coe_length, Order.height_eq_krullDim_Iic, ← range_subIdeal_eq_Iic]
  exact Order.krullDim_eq_of_orderIso (subIdealEmb (R := k)).orderIso

/-- **`Twist k` has length `[k : φ(k)] = n` over `k`**, `n` being DaRT's index: the `k`-submodules
of `Twist k` are exactly the `φ(k)`-subspaces of `k` (`twistSubmoduleOrderIso`). -/
theorem length_twist_eq_finrank [FiniteDimensional ↥(SkewPolynomial.φ (R := k)).fieldRange k] :
    Module.length k (Twist k) = Module.finrank ↥(SkewPolynomial.φ (R := k)).fieldRange k := by
  have hkr : Order.krullDim (Submodule ↥(SkewPolynomial.φ (R := k)).fieldRange k)
      = Order.krullDim (Submodule k (Twist k)) :=
    Order.krullDim_eq_of_orderIso twistSubmoduleOrderIso
  have hlen : Module.length k (Twist k)
      = Module.length ↥(SkewPolynomial.φ (R := k)).fieldRange k := by
    apply WithBot.coe_injective
    rw [Module.coe_length, Module.coe_length, hkr]
  rw [hlen, Module.length_eq_finrank]

/-- **`Dual k` has composition length `[k : φ(k)] + 1` over itself**, provided `[k : φ(k)] < ∞`:
the chain `0 ⊂ subIdeal V₁ ⊂ ⋯ ⊂ subIdeal ⊤ ⊂ Dual k`, whose last step is `1`
(`isCoatom_subIdealTop`) and whose first part has length `[k : φ(k)]`
(`length_twist_eq_length_subIdealTop`, `length_twist_eq_finrank`). -/
theorem length_dual_eq [FiniteDimensional ↥(SkewPolynomial.φ (R := k)).fieldRange k] :
    Module.length (Dual k) (Dual k)
      = Module.finrank ↥(SkewPolynomial.φ (R := k)).fieldRange k + 1 := by
  rw [length_eq_add_submodule (subIdeal (⊤ : Submodule k (Twist k)) : Ideal (Dual k)),
    ← length_twist_eq_length_subIdealTop, length_twist_eq_finrank,
    Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr isCoatom_subIdealTop)]

end Field

end SkewSquareZero

end DartLean
