module

public import DartLean.Slop.Injectivity.FIInjectiveAbelianUGP

@[expose] public section

universe u

namespace DartLean

/-! # `T_101256` — Abelian ∧ NI ∧ left FI-injective ⟹ UGP on the right

**No citation.**  No published source is known; extends `T_100535` (the commutative case).  Engine:
`FIAbelianUGP.p157_right_of_sq_zero`.

Let `a R = b R`, `a = b v`, `b = a w`.
1. Take a left ideal `K` maximal with `K ∩ R b = 0`; `R b ⊕ K` is essential.  Left FI applied to
   the projection `K ⊕ R b → R b` gives `c` with `K c = 0`, `b c = b`.
2. `l(c²) = l(c)` by maximality of `K`, so left P-injectivity gives `c = c² y`.  Put `e = c y`;
   then `b e = b`, `K e = 0`, and `x = (1 - e) c` has `x² = 0`, `e - e² = x y`.
3. NI: `x y` is nilpotent, so `e₁ = 1 - (1 - eⁿ)ⁿ` is idempotent, `b e₁ = b`, `K e₁ = 0`.
4. Abelian: `e₁` is central.  `z = e₁ (1 - v w)` kills `R b ⊕ K`, so `z ∈ Z(_R R) = J(R)`.
   `u = e₁ v + (1 - e₁)` and `u' = e₁ w + (1 - e₁)` have `u u' = 1 - z`, a unit; an Abelian ring
   is Dedekind-finite, so `u` is a unit, and `b u = a`.

**Sharpening**: NI is used only as "`t² = 0 ⟹ t r` nilpotent" (`p157_right_of_sq_zero`); no DaRT
property expresses this.
-/

variable {R : Type u} [Ring R]

/-- **T_101256** (side codes `0:40 ∧ 0:33 ∧ 2:108 ⟹ 3:157`): *Abelian ∧ NI ∧ left FI-injective ⟹
UGP on the right.* -/
@[dart_ring_theorem]
theorem T_101256 : P_40 R ∧ P_33 R ∧ P_108.left R → P_157.right R :=
  fun ⟨hab, h33, h⟩ => FIAbelianUGP.p157_right_of_ni hab h33 h

/-- Mirror of `T_101256`: *Abelian ∧ NI ∧ right FI-injective ⟹ UGP on the left.* -/
theorem T_101256_mirror : P_40 R ∧ P_33 R ∧ P_108.right R → P_157.left R :=
  fun ⟨hab, h33, h⟩ => (RingProperty.left_iff_right_op R).mpr <|
    T_101256 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P_40).mp hab,
      (SymmetricRingProperty.symmetric_iff R P_33).mp h33, (RingProperty.right_iff_left_op R).mp h⟩

end DartLean
