module

public import DartLean.Slop.Socle.MaxRingCountableFree
public import DartLean.RingProperties.P_8.Def
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.RingProperties.P_149.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100524` — a countable right max domain is right Ore

There is no literature citation: the argument is this project's own.

**Proof** (`MaxRingIND.nonempty_oreSet_of_countable_of_P_148_left`, left-handed).  If `R` is not
left Ore, there are `a, b ≠ 0` with `R a ∩ R b = 0`.  Right multiplication by `b` is an injective
endomorphism of `_R R` with range `R b`, so `R a, R a b, R a b², …` are independent and free.  A
simple quotient `S` of an injective module containing `R` (left max) is cyclic, hence countable,
and every family `ℕ → S` of values on the `a bⁱ` extends to `R`, so `Set ℕ ↪ Hom(R, S) ≅ S` —
Cantor (`MaxRingIND.false_of_P_148_left_of_injective_endo`).
-/

variable {R : Type u} [Ring R]

/-- **T_100524** (side codes `0 ∧ 0 ∧ 3 ⟹ 3`): *countable ∧ domain ∧ right max ⟹ right Ore*. -/
@[dart_ring_theorem]
theorem T_100524 : P_149 R ∧ P_8 R ∧ P_148.right R → P_94.right R := by
  rintro ⟨hc, hd, hm⟩
  have : Countable R := hc
  have : IsDomain R := hd
  exact MaxRingIND.nonempty_oreSet_op_of_countable_of_P_148_right hm

/-- Mirror of **T_100524** (side codes `0 ∧ 0 ∧ 2 ⟹ 2`): *countable ∧ domain ∧ left max ⟹ left
Ore*. -/
theorem T_100524_left : P_149 R ∧ P_8 R ∧ P_148.left R → P_94.left R := by
  rintro ⟨hc, hd, hm⟩
  have : Countable R := hc
  have : IsDomain R := hd
  exact MaxRingIND.nonempty_oreSet_of_countable_of_P_148_left hm

end DartLean
