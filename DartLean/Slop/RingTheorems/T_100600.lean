module

public import DartLean.RingProperties.P_54.Def
public import DartLean.RingProperties.P_61.Def
public import DartLean.RingProperties.P_151.Def
public import DartLean.Slop.Fields.PythagoreanFieldHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100600` — periodic ∧ field ⟹ perfect field

**Proof.**  Let `p` be the exponential characteristic.  For `x` with `x ^ n = x` (`n > 1`) the set
of powers of `x` is finite and Frobenius `y ↦ y ^ p` maps it into itself injectively (a field is
reduced), hence onto; so `x` is a `p`-th power.  Frobenius is onto, so the field is perfect
(`PythagoreanFieldHelpers.perfectField_of_periodic`).  Equivalently: a periodic field is algebraic
over `𝔽_p`, and such fields are perfect.  The other natural conclusion, "not ordered", is already
derivable in DaRT.
-/

open PythagoreanFieldHelpers

variable {R : Type u} [Ring R]

/-- **T_100600** under its entry name. -/
@[dart_ring_theorem]
theorem T_100600 : P_151 R ∧ P_54 R → P_61 R := by
  rintro ⟨h151, hf⟩
  let := hf.toField
  exact ⟨hf, perfectField_of_periodic h151⟩

end DartLean
