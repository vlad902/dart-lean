module

public import DartLean.Slop.Duo.DuoTransferHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100586` — left duo ∧ right CS ⟹ left CS

**Proof (the duo trick).**  Every left ideal `I` is two-sided, so it is a right ideal; right CS puts
it essentially inside a right direct summand `eR`. Idempotents of a left duo ring are central (`Re`,
`R(1-e)` two-sided), so `eR = Re` and `(1-e)R = R(1-e)` are two-sided and give a left decomposition
`R = Re ⊕ R(1-e)`. A nonzero left ideal `K ⊆ Re` is two-sided, hence a right ideal inside `eR`, so
it meets `I`: `I` is essential in `Re` as a left ideal.  Lean: `DuoTransfer.P_110_left_of_duo` reads
left ideals as right ideals via `DistributiveQuasiDuo.opIdeal` (same carrier, an order embedding
preserving `⊥`, `⊤`, `⊓`, `⊔`) and pulls the summands back with
`DuoTransfer.exists_opIdeal_eq_of_isCompl`.

The side pairing matters: duo and the hypothesis on the *same* side do not suffice in general
(there are ring-table clashes for the analogous same-side rows of CS and linear compactness).
No published source is known; the proof is this project's own.
-/

variable {R : Type u} [Ring R]

/-- **T_100586** (`2:84 ∧ 3:110 ⟹ 2:110`): *left duo ∧ right CS ⟹ left CS.* -/
@[dart_ring_theorem]
theorem T_100586 : P_84.left R ∧ P_110.right R → P_110.left R :=
  fun ⟨hduo, h⟩ => DuoTransfer.P_110_left_of_duo hduo h

/-- Mirror of T_100586 (`3:84 ∧ 2:110 ⟹ 3:110`). -/
theorem T_100586_right : P_84.right R ∧ P_110.left R → P_110.right R :=
  fun ⟨hduo, h⟩ =>
    DuoTransfer.P_110_left_of_duo (R := Rᵐᵒᵖ) hduo ((RingProperty.left_iff_right_op R).mp h)

end DartLean
