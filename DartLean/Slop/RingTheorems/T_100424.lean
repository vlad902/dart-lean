module

public import DartLean.Slop.Injectivity.SimpleInjectiveRules

@[expose] public section

universe u

namespace DartLean

/-! # `T_100424` — right uniserial ∧ left duo ⟹ right simple-injective

**Citation.**  None (no published source identified; `citation: []`).

**Proof** (`SimpleInjectiveRules.P_107_left_of_chain_of_duo`, left-handed: left uniserial ∧ right
duo ⟹ left simple-injective).  The formal proof is more direct than the entry's sketch: it does
not use that a chain ring is local, nor the unique minimal ideal.  For `f : T → R` with simple
image `K` and `k = f t ≠ 0`: comparing `R t` with the atom `K` gives `k ∈ R t ⊆ t R`, so
`k = t c`; for `x ∈ T` write `f x = s k`; `u = x - s t ∈ ker f`, and comparing `R u` with `R t`
(the case `t ∈ R u` would give `k = 0`) gives `u ∈ R t`, so `u c = 0` and `f x = x c`.

**Statement vs. entry.**  Same as the entry. -/

variable {R : Type u} [Ring R]

/-- **T_100424**: right uniserial ∧ left duo ⟹ right simple-injective. -/
@[dart_ring_theorem]
theorem T_100424 :
    P_76.right R ∧ P_84.left R → P_107.right R :=
  fun ⟨h76, h84⟩ => SimpleInjectiveRules.P_107_left_of_chain_of_duo (R := Rᵐᵒᵖ) h76
    (P_84.well_defined (RingEquiv.opOp R) h84)

end DartLean
