module

public import DartLean.Slop.Injectivity.IkedaNakayamaNoetherian
public import DartLean.RingProperties.P_80.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100139` — a right self-injective ring is right Ikeda–Nakayama

**Citation** (`T_100139/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Corollary 1.38(1), p. 22: every right self-injective ring
is right IN.

**Statement vs entry.**  Same as the entry (`PROP_000080` right ⟹ `PROP_000106` right); the
mirror (`T_100139_left`) is proved too, matching `symmetric: true`.

Proof: `P_106.left` is the Ikeda–Nakayama identity `r(A ⊓ B) = r(A) + r(B)` for left ideals,
which over a left self-injective ring is `exists_add_of_inf_rightAnn` (Baer extension of
`u + v ↦ u x` from `A + B`); see `P_106_left_of_injective`. -/

variable {R : Type u} [Ring R]

/-- Left-handed form of **T_100139**: left self-injective ⟹ left Ikeda–Nakayama. -/
theorem T_100139_left : P_80.left R → P_106.left R := P_106_left_of_injective

/-- **T_100139** (DaRT side codes `3 ⟹ 3`): *right self-injective ⟹ right Ikeda–Nakayama*. -/
@[dart_ring_theorem]
theorem T_100139 : P_80.right R → P_106.right R := P_106_left_of_injective (R := Rᵐᵒᵖ)

end DartLean
