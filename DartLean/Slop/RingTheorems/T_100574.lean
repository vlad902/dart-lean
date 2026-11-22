module

public import DartLean.Slop.Annihilators.AbelianHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100574` — NI ∧ left Bezout ⟹ Abelian

**Proof** (`P_40_of_P_33_of_span_pair` in `DartLean/Slop/Annihilators/AbelianHelpers.lean`).  Elementary.
Let `e² = e` and `x = e r (1 - e)`, so `e x = x` and `x e = 0`.  Write `Re + Rx = Rg` with
`g = a e + b x`, `e = c g`, `x = d g`.  Then `0 = x e = d a e` and `e = e e = c a e`, so
`(a e d)² = 0` and `e d = c (a e d)` is nilpotent (NI), hence so is `e d b`.  As `x = e d g` and
`g (1 - e) = b x`, `x = x (1 - e) = (e d b) x = (e d b)ⁿ x = 0`.  So `eR(1 - e) = 0`, and
likewise `(1 - e)Re = 0`: `e` is central.

Only "every two-generated left ideal is principal" is used from Bezout, and from NI only that the
nilpotents are closed under left and right multiplication (not under addition).  This direct computation avoids
NI ⟹ IC and a splitting of `Re ⊕ Rx`.

No published source is known: this is this project's own proof.
-/

variable {R : Type u} [Ring R]

/-- **T_100574** (matching `T_100574/LOG.yaml`, side codes `0:33 ∧ 2:67 ⟹ 0:40`):
*NI ∧ left Bezout ⟹ Abelian.* -/
@[dart_ring_theorem]
theorem T_100574 : P_33 R ∧ P_67.left R → P_40 R :=
  fun ⟨h33, h67⟩ => P_40_of_P_33_of_P_67_left h33 h67

/-- **T_100574, mirror** (`0:33 ∧ 3:67 ⟹ 0:40`): *NI ∧ right Bezout ⟹ Abelian.* -/
theorem T_100574_right : P_33 R ∧ P_67.right R → P_40 R := fun ⟨h33, h67⟩ =>
  (SymmetricRingProperty.symmetric_iff R P_40).mpr
    (T_100574 (R := Rᵐᵒᵖ) ⟨P_33.symmetric h33, h67⟩)

end DartLean
