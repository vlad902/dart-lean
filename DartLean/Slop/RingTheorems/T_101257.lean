module

public import DartLean.Slop.Injectivity.FIInjectiveAbelianUGP

@[expose] public section

universe u

namespace DartLean

/-! # `T_101257` — Abelian ∧ left FI-injective ∧ lift/rad ⟹ UGP on the right

**No citation.**  No published source is known.  Engine: `FIAbelianUGP.p157_right_of_lift`.

Let `a R = b R`, `a = b v`, `b = a w`.
1. Take a left ideal `K` maximal with `K ∩ R b = 0`; `R b ⊕ K` is essential.  Left FI applied to
   the projection `K ⊕ R b → R b` gives `c` with `K c = 0`, `b c = b`.
2. `c² - c` kills the essential left ideal `R b ⊕ K`, so `c² - c ∈ Z(_R R) = J(R)` (left
   P-injectivity).  lift/rad gives an idempotent `e`, central (Abelian), with `j = c - e ∈ J`.
3. `b (1 - e) = b j`, so `b (1 - e) (1 - j) = 0` and `b e = b`; for `k ∈ K`, `k e = -k j`, so
   `k e (1 + j) = 0` and `k e = 0`.
4. Abelian: `e` is central.  `z = e (1 - v w)` kills `R b ⊕ K`, so `z ∈ Z(_R R) = J(R)`.
   `u = e v + (1 - e)` and `u' = e w + (1 - e)` have `u u' = 1 - z`, a unit; an Abelian ring
   is Dedekind-finite, so `u` is a unit, and `b u = a`.
-/

variable {R : Type u} [Ring R]

/-- **T_101257** (side codes `0:40 ∧ 2:108 ∧ 0:26 ⟹ 3:157`): *Abelian ∧ left FI-injective ∧
lift/rad ⟹ UGP on the right.* -/
@[dart_ring_theorem]
theorem T_101257 : P_40 R ∧ P_108.left R ∧ P_26 R → P_157.right R :=
  fun ⟨hab, h, hlift⟩ => FIAbelianUGP.p157_right_of_lift hab h hlift

/-- Mirror of `T_101257`: *Abelian ∧ right FI-injective ∧ lift/rad ⟹ UGP on the left.* -/
theorem T_101257_mirror : P_40 R ∧ P_108.right R ∧ P_26 R → P_157.left R :=
  fun ⟨hab, h, hlift⟩ => (RingProperty.left_iff_right_op R).mpr <|
    T_101257 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P_40).mp hab,
      (RingProperty.right_iff_left_op R).mp h, (SymmetricRingProperty.symmetric_iff R P_26).mp hlift⟩

end DartLean
