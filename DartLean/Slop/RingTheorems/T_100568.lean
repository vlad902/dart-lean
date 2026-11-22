module

public import DartLean.Slop.Distributive.SerialHelpers
public import DartLean.RingProperties.P_67.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100568` — left serial ∧ right Bezout ⟹ left Bezout

**Proof.**  Let `1 = ∑ eᵢ` with orthogonal idempotents and every `R eᵢ` uniserial
(`NoethSerial.exists_family_left`).  By the block criterion `SerialHelpers.isBezout_of_block` it
suffices that `eᵢ R eⱼ = 0` whenever `R eᵢ ≇ R eⱼ` (`SerialHelpers.block_of_isBezout_op`, a
top-multiplicity count).  Suppose `0 ≠ x ∈ eᵢ R eⱼ`, put `f = eⱼ` and let `F` be the sum of the
`m` summands `e_k ≅ f`.  Right Bezout makes the 2-generated right ideal `xR + FR` equal to `yR`;
from `x = ya`, `F = yb`, `y = xs + Ft` one gets `x = x(fsaf)`, so `fsaf` is a unit of the local
corner `fRf`, and then `m + 1` rows `ρ_p ∈ fR` and columns `κ_q ∈ Rf` with `ρ_p κ_q = δ_pq f`.
Every entry of `fR(1 - F)` is radical (non-isomorphic summands, `rel_of_not_mem_jacobson`), so
factoring through the `m` summands gives an `(m+1) × m` matrix with a right inverse over the
division ring `fRf ⧸ J(fRf)`, contradicting the rank condition.  Right Bezout is used only for 2-generated right ideals.

**Citation:** none (`citation: []`). -/

variable {R : Type u} [Ring R]

/-- **T_100568** (DaRT side codes `2 ∧ 3 ⟹ 2`): *left serial ∧ right Bezout ⟹ left Bezout.* -/
@[dart_ring_theorem]
theorem T_100568 : P_77.left R ∧ P_67.right R → P_67.left R := fun ⟨h77, h67⟩ =>
  have : IsBezout Rᵐᵒᵖ := h67
  SerialHelpers.isBezout_of_P_77_left_of_isBezout_op h77

/-- Mirror of `T_100568`: *right serial ∧ left Bezout ⟹ right Bezout.* -/
theorem T_100568_right : P_77.right R ∧ P_67.left R → P_67.right R := fun ⟨h77, h67⟩ =>
  T_100568 (R := Rᵐᵒᵖ) ⟨h77, P_67.well_defined (RingEquiv.opOp R) h67⟩

end DartLean
