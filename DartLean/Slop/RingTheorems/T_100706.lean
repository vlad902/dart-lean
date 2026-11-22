module

public import DartLean.RingProperties.P_32.Def
public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.Injectivity.PInjective

@[expose] public section

universe u

namespace DartLean

/-! # `T_100706` — semicommutative ∧ right principally injective ⟹ left duo

**Proof.**  This project's own.  Native (left P-injective) form: `R` is left P-injective iff
`l(a) ⊆ l(b) ⟹ b ∈ aR` (Nicholson–Yousif, *Quasi-Frobenius Rings*, Lemma 5.1;
`PInjective.P_95_iff`).  If `R` is semicommutative, `x a = 0 ⟹ x r a = 0`, so
`l(a) ⊆ l(r a)` and hence `r a ∈ a R` for all `a, r`: every principal right ideal, hence every
right ideal, is two-sided.  Applied to `Rᵐᵒᵖ` this is the DaRT row.

Left duo implies semicommutative (`a x = y a` gives `a x b = y a b`), so on right P-injective
rings semicommutative ⟺ left duo.
-/

namespace SemicommPInjDuo

variable {S : Type u} [Ring S]

/-- Semicommutative ∧ left P-injective ⟹ `r a ∈ a S` for all `a, r`. -/
theorem exists_mul_eq (h32 : P_32 S) (h95 : P_95.left S) (a r : S) :
    ∃ x : S, r * a = a * x :=
  (P_95_iff S).mp h95 a (r * a) fun x hx => by
    rw [← mul_assoc]; exact h32 x a hx r

/-- Semicommutative ∧ left P-injective ⟹ right duo. -/
theorem P_84_right (h32 : P_32 S) (h95 : P_95.left S) : P_84.right S := by
  intro I
  refine ⟨fun {z} c hz => ?_⟩
  obtain ⟨y, hy⟩ := exists_mul_eq h32 h95 (MulOpposite.unop z) (MulOpposite.unop c)
  have : z * c = MulOpposite.op y * z := by
    apply MulOpposite.unop_injective; simp [hy]
  rw [this]; exact I.smul_mem _ hz

end SemicommPInjDuo

variable {R : Type u} [Ring R]

/-- **T_100706** (matching `T_100706/LOG.yaml`, side codes `0:32 ∧ 3:95 ⟹ 2:84`):
*semicommutative ∧ right principally injective ⟹ left duo.* -/
@[dart_ring_theorem]
theorem T_100706 : P_32 R ∧ P_95.right R → P_84.left R := fun ⟨h32, h95⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (SemicommPInjDuo.P_84_right (P_32.symmetric h32) ((RingProperty.right_iff_left_op R).mp h95))

/-- **T_100706, mirror** (`0:32 ∧ 2:95 ⟹ 3:84`). -/
theorem T_100706_mirror : P_32 R ∧ P_95.left R → P_84.right R := fun ⟨h32, h95⟩ =>
  SemicommPInjDuo.P_84_right h32 h95

end DartLean
