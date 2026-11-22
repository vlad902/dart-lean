module

public import DartLean.Slop.RingProperties.P_144.Meta
import DartLean.Slop.Matrix.Compressible
public import DartLean.Slop.Rings.R_72.Subsets

@[expose] public section

namespace DartLean

/-! # `RING_000072` is compressible (`PROP_000144`)

Write `x = e72 a b c d p q r s t`; the radical `J = {a = b = c = d = r = 0}` squares to zero and
`R_72` has characteristic `2`.

* **Reduction to "diagonal" idempotents.**  For an idempotent `e`, the element
  `f = e72 a b c d 0 0 r 0 0` (drop the radical coordinates) is again idempotent, `n = e + f ∈ J`,
  and `u = 1 + n` satisfies `u² = 1`, `e u = e f = u f`; so `e = u f u⁻¹` and, compressibility of a
  corner being invariant under ring automorphisms (`DartLean.image_cornerCenter'`, `DartLean.image_centerCorner'`),
  it suffices to treat the sixteen idempotents `f`.
* **The diagonal case.**  For each of them, an element `x = f y f` commuting with `f bᵢ f` for the
  nine coordinate basis elements `bᵢ` is `0` or `f` — a finite check over `y`.  Both lie in
  `f Z(R) f` (as `f 0 f`, `f 1 f`). -/

namespace R_72

open R_72

/-- Cheap decidability of `∀` over `ZMod 2`, keeping the nested instance terms of the `decide`
calls below small. -/
private instance decForallZMod2 (P : ZMod 2 → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff (P 0 ∧ P 1) ⟨fun h x => by fin_cases x; exacts [h.1, h.2], fun h => ⟨h 0, h 1⟩⟩

theorem add_self (x : R_72) : x + x = 0 := by
  obtain ⟨a, b, c, d, p, q, r, s, t, rfl⟩ := e72_surjective x
  change e72 a b c d p q r s t + e72 a b c d p q r s t = (0 : ↥S_72)
  rw [e72_add, e72_zero, DartLean.e72_eq_iff_params]
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  exact ⟨h a, h b, h c, h d, h p, h q, h r, h s, h t⟩

/-- `f` is *good* when every element `f y f` commuting with the nine elements `f bᵢ f`
(`bᵢ` the coordinate basis) is `0` or `f`. -/
def Good (f : ↥S_72) : Prop :=
  ∀ y : ↥S_72, (∀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ : ZMod 2,
    f * y * f * (f * e72 b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ * f) =
      f * e72 b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ * f * (f * y * f)) →
    f * y * f = 0 ∨ f * y * f = f

theorem good_00000 : Good (e72 0 0 0 0 0 0 0 0 0) := by
  intro y T
  have T1 := T 1 0 0 0 0 0 0 0 0
  have T2 := T 0 1 0 0 0 0 0 0 0
  have T3 := T 0 0 1 0 0 0 0 0 0
  have T4 := T 0 0 0 1 0 0 0 0 0
  have T5 := T 0 0 0 0 1 0 0 0 0
  have T6 := T 0 0 0 0 0 1 0 0 0
  have T7 := T 0 0 0 0 0 0 1 0 0
  have T8 := T 0 0 0 0 0 0 0 1 0
  have T9 := T 0 0 0 0 0 0 0 0 1
  clear T
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, hy⟩ := e72_surjective y
  subst hy
  rw [e72_zero]
  simp only [e72_mul_e72, mul_zero, zero_mul, mul_one, add_zero] at T1 T2 T3 T4 T5 T6 T7 T8 T9 ⊢
  revert T1 T2 T3 T4 T5 T6 T7 T8 T9
  revert y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉
  simp only [forall_const]
  decide

theorem good_00001 : Good (e72 0 0 0 0 0 0 1 0 0) := by
  intro y T
  have T1 := T 1 0 0 0 0 0 0 0 0
  have T2 := T 0 1 0 0 0 0 0 0 0
  have T3 := T 0 0 1 0 0 0 0 0 0
  have T4 := T 0 0 0 1 0 0 0 0 0
  have T5 := T 0 0 0 0 1 0 0 0 0
  have T6 := T 0 0 0 0 0 1 0 0 0
  have T7 := T 0 0 0 0 0 0 1 0 0
  have T8 := T 0 0 0 0 0 0 0 1 0
  have T9 := T 0 0 0 0 0 0 0 0 1
  clear T
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, hy⟩ := e72_surjective y
  subst hy
  rw [e72_zero]
  simp only [e72_mul_e72, DartLean.e72_eq_iff_params, mul_zero, zero_mul, mul_one, one_mul, add_zero, true_and,
    and_true] at T1 T2 T3 T4 T5 T6 T7 T8 T9 ⊢
  revert T1 T2 T3 T4 T5 T6 T7 T8 T9
  revert y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉
  simp only [forall_const]
  decide

theorem good_10010 : Good (e72 1 0 0 1 0 0 0 0 0) := by
  intro y T
  have T1 := T 1 0 0 0 0 0 0 0 0
  have T2 := T 0 1 0 0 0 0 0 0 0
  have T3 := T 0 0 1 0 0 0 0 0 0
  have T4 := T 0 0 0 1 0 0 0 0 0
  have T5 := T 0 0 0 0 1 0 0 0 0
  have T6 := T 0 0 0 0 0 1 0 0 0
  have T7 := T 0 0 0 0 0 0 1 0 0
  have T8 := T 0 0 0 0 0 0 0 1 0
  have T9 := T 0 0 0 0 0 0 0 0 1
  clear T
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, hy⟩ := e72_surjective y
  subst hy
  rw [e72_zero]
  simp only [e72_mul_e72, DartLean.e72_eq_iff_params, mul_zero, zero_mul, mul_one, one_mul, add_zero,
    zero_add, true_and, and_true] at T1 T2 T3 T4 T5 T6 T7 T8 T9 ⊢
  revert T1 T2 T3 T4 T5 T6 T7 T8 T9
  revert y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉
  simp only [forall_const]
  decide

theorem good_10011 : Good (e72 1 0 0 1 0 0 1 0 0) := by
  intro y T
  have T1 := T 1 0 0 0 0 0 0 0 0
  have T2 := T 0 1 0 0 0 0 0 0 0
  have T3 := T 0 0 1 0 0 0 0 0 0
  have T4 := T 0 0 0 1 0 0 0 0 0
  have T5 := T 0 0 0 0 1 0 0 0 0
  have T6 := T 0 0 0 0 0 1 0 0 0
  have T7 := T 0 0 0 0 0 0 1 0 0
  have T8 := T 0 0 0 0 0 0 0 1 0
  have T9 := T 0 0 0 0 0 0 0 0 1
  clear T
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, hy⟩ := e72_surjective y
  subst hy
  rw [e72_zero]
  simp only [e72_mul_e72, DartLean.e72_eq_iff_params, mul_zero, zero_mul, mul_one, one_mul, add_zero,
    zero_add, true_and, and_true] at T1 T2 T3 T4 T5 T6 T7 T8 T9 ⊢
  revert T1 T2 T3 T4 T5 T6 T7 T8 T9
  revert y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉
  simp only [and_imp]
  intros
  subst_vars
  decide +revert

theorem good_10000 : Good (e72 1 0 0 0 0 0 0 0 0) := by
  intro y T
  have T1 := T 1 0 0 0 0 0 0 0 0
  have T2 := T 0 1 0 0 0 0 0 0 0
  have T3 := T 0 0 1 0 0 0 0 0 0
  have T4 := T 0 0 0 1 0 0 0 0 0
  have T5 := T 0 0 0 0 1 0 0 0 0
  have T6 := T 0 0 0 0 0 1 0 0 0
  have T7 := T 0 0 0 0 0 0 1 0 0
  have T8 := T 0 0 0 0 0 0 0 1 0
  have T9 := T 0 0 0 0 0 0 0 0 1
  clear T
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, hy⟩ := e72_surjective y
  subst hy
  rw [e72_zero]
  simp only [e72_mul_e72, DartLean.e72_eq_iff_params, mul_zero, zero_mul, mul_one, one_mul, add_zero,
    and_true] at T1 T2 T3 T4 T5 T6 T7 T8 T9 ⊢
  revert T1 T2 T3 T4 T5 T6 T7 T8 T9
  revert y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉
  simp only [forall_const]
  decide

theorem good_10001 : Good (e72 1 0 0 0 0 0 1 0 0) := by
  intro y T
  have T1 := T 1 0 0 0 0 0 0 0 0
  have T2 := T 0 1 0 0 0 0 0 0 0
  have T3 := T 0 0 1 0 0 0 0 0 0
  have T4 := T 0 0 0 1 0 0 0 0 0
  have T5 := T 0 0 0 0 1 0 0 0 0
  have T6 := T 0 0 0 0 0 1 0 0 0
  have T7 := T 0 0 0 0 0 0 1 0 0
  have T8 := T 0 0 0 0 0 0 0 1 0
  have T9 := T 0 0 0 0 0 0 0 0 1
  clear T
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, hy⟩ := e72_surjective y
  subst hy
  rw [e72_zero]
  simp only [e72_mul_e72, DartLean.e72_eq_iff_params, mul_zero, zero_mul, mul_one, one_mul, add_zero,
    zero_add, true_and, and_true] at T1 T2 T3 T4 T5 T6 T7 T8 T9 ⊢
  revert T1 T2 T3 T4 T5 T6 T7 T8 T9
  revert y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉
  simp only [forall_const]
  decide

theorem good_00010 : Good (e72 0 0 0 1 0 0 0 0 0) := by
  intro y T
  have T1 := T 1 0 0 0 0 0 0 0 0
  have T2 := T 0 1 0 0 0 0 0 0 0
  have T3 := T 0 0 1 0 0 0 0 0 0
  have T4 := T 0 0 0 1 0 0 0 0 0
  have T5 := T 0 0 0 0 1 0 0 0 0
  have T6 := T 0 0 0 0 0 1 0 0 0
  have T7 := T 0 0 0 0 0 0 1 0 0
  have T8 := T 0 0 0 0 0 0 0 1 0
  have T9 := T 0 0 0 0 0 0 0 0 1
  clear T
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, hy⟩ := e72_surjective y
  subst hy
  rw [e72_zero]
  simp only [e72_mul_e72, DartLean.e72_eq_iff_params, mul_zero, zero_mul, mul_one, one_mul, add_zero,
    zero_add, true_and, and_true] at T1 T2 T3 T4 T5 T6 T7 T8 T9 ⊢
  revert T1 T2 T3 T4 T5 T6 T7 T8 T9
  revert y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉
  simp only [forall_const]
  decide

theorem good_00011 : Good (e72 0 0 0 1 0 0 1 0 0) := by
  intro y T
  have T1 := T 1 0 0 0 0 0 0 0 0
  have T2 := T 0 1 0 0 0 0 0 0 0
  have T3 := T 0 0 1 0 0 0 0 0 0
  have T4 := T 0 0 0 1 0 0 0 0 0
  have T5 := T 0 0 0 0 1 0 0 0 0
  have T6 := T 0 0 0 0 0 1 0 0 0
  have T7 := T 0 0 0 0 0 0 1 0 0
  have T8 := T 0 0 0 0 0 0 0 1 0
  have T9 := T 0 0 0 0 0 0 0 0 1
  clear T
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, hy⟩ := e72_surjective y
  subst hy
  rw [e72_zero]
  simp only [e72_mul_e72, DartLean.e72_eq_iff_params, mul_zero, zero_mul, mul_one, one_mul, add_zero,
    zero_add, true_and, and_true] at T1 T2 T3 T4 T5 T6 T7 T8 T9 ⊢
  revert T1 T2 T3 T4 T5 T6 T7 T8 T9
  revert y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉
  simp only [forall_const]
  decide

theorem good_11000 : Good (e72 1 1 0 0 0 0 0 0 0) := by
  intro y T
  have T1 := T 1 0 0 0 0 0 0 0 0
  have T2 := T 0 1 0 0 0 0 0 0 0
  have T3 := T 0 0 1 0 0 0 0 0 0
  have T4 := T 0 0 0 1 0 0 0 0 0
  have T5 := T 0 0 0 0 1 0 0 0 0
  have T6 := T 0 0 0 0 0 1 0 0 0
  have T7 := T 0 0 0 0 0 0 1 0 0
  have T8 := T 0 0 0 0 0 0 0 1 0
  have T9 := T 0 0 0 0 0 0 0 0 1
  clear T
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, hy⟩ := e72_surjective y
  subst hy
  rw [e72_zero]
  simp only [e72_mul_e72, DartLean.e72_eq_iff_params, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add,
    and_true] at T1 T2 T3 T4 T5 T6 T7 T8 T9 ⊢
  revert T1 T2 T3 T4 T5 T6 T7 T8 T9
  revert y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉
  simp only [forall_const]
  decide

theorem good_11001 : Good (e72 1 1 0 0 0 0 1 0 0) := by
  intro y T
  have T1 := T 1 0 0 0 0 0 0 0 0
  have T2 := T 0 1 0 0 0 0 0 0 0
  have T3 := T 0 0 1 0 0 0 0 0 0
  have T4 := T 0 0 0 1 0 0 0 0 0
  have T5 := T 0 0 0 0 1 0 0 0 0
  have T6 := T 0 0 0 0 0 1 0 0 0
  have T7 := T 0 0 0 0 0 0 1 0 0
  have T8 := T 0 0 0 0 0 0 0 1 0
  have T9 := T 0 0 0 0 0 0 0 0 1
  clear T
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, hy⟩ := e72_surjective y
  subst hy
  rw [e72_zero]
  simp only [e72_mul_e72, DartLean.e72_eq_iff_params, mul_zero, zero_mul, mul_one, one_mul, add_zero,
    zero_add, true_and, and_true] at T1 T2 T3 T4 T5 T6 T7 T8 T9 ⊢
  revert T1 T2 T3 T4 T5 T6 T7 T8 T9
  revert y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉
  simp only [forall_const]
  decide

theorem good_10100 : Good (e72 1 0 1 0 0 0 0 0 0) := by
  intro y T
  have T1 := T 1 0 0 0 0 0 0 0 0
  have T2 := T 0 1 0 0 0 0 0 0 0
  have T3 := T 0 0 1 0 0 0 0 0 0
  have T4 := T 0 0 0 1 0 0 0 0 0
  have T5 := T 0 0 0 0 1 0 0 0 0
  have T6 := T 0 0 0 0 0 1 0 0 0
  have T7 := T 0 0 0 0 0 0 1 0 0
  have T8 := T 0 0 0 0 0 0 0 1 0
  have T9 := T 0 0 0 0 0 0 0 0 1
  clear T
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, hy⟩ := e72_surjective y
  subst hy
  rw [e72_zero]
  simp only [e72_mul_e72, DartLean.e72_eq_iff_params, mul_zero, zero_mul, mul_one, one_mul, add_zero,
    zero_add, true_and, and_true] at T1 T2 T3 T4 T5 T6 T7 T8 T9 ⊢
  revert T1 T2 T3 T4 T5 T6 T7 T8 T9
  revert y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉
  simp only [forall_const]
  decide

theorem good_10101 : Good (e72 1 0 1 0 0 0 1 0 0) := by
  intro y T
  have T1 := T 1 0 0 0 0 0 0 0 0
  have T2 := T 0 1 0 0 0 0 0 0 0
  have T3 := T 0 0 1 0 0 0 0 0 0
  have T4 := T 0 0 0 1 0 0 0 0 0
  have T5 := T 0 0 0 0 1 0 0 0 0
  have T6 := T 0 0 0 0 0 1 0 0 0
  have T7 := T 0 0 0 0 0 0 1 0 0
  have T8 := T 0 0 0 0 0 0 0 1 0
  have T9 := T 0 0 0 0 0 0 0 0 1
  clear T
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, hy⟩ := e72_surjective y
  subst hy
  rw [e72_zero]
  simp only [e72_mul_e72, DartLean.e72_eq_iff_params, mul_zero, zero_mul, mul_one, one_mul, add_zero,
    zero_add, true_and, and_true] at T1 T2 T3 T4 T5 T6 T7 T8 T9 ⊢
  revert T1 T2 T3 T4 T5 T6 T7 T8 T9
  revert y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉
  simp only [and_self_left, forall_const]
  decide

theorem good_01010 : Good (e72 0 1 0 1 0 0 0 0 0) := by
  intro y T
  have T1 := T 1 0 0 0 0 0 0 0 0
  have T2 := T 0 1 0 0 0 0 0 0 0
  have T3 := T 0 0 1 0 0 0 0 0 0
  have T4 := T 0 0 0 1 0 0 0 0 0
  have T5 := T 0 0 0 0 1 0 0 0 0
  have T6 := T 0 0 0 0 0 1 0 0 0
  have T7 := T 0 0 0 0 0 0 1 0 0
  have T8 := T 0 0 0 0 0 0 0 1 0
  have T9 := T 0 0 0 0 0 0 0 0 1
  clear T
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, hy⟩ := e72_surjective y
  subst hy
  rw [e72_zero]
  simp only [e72_mul_e72, DartLean.e72_eq_iff_params, mul_zero, zero_mul, mul_one, one_mul, add_zero,
    zero_add, true_and, and_true] at T1 T2 T3 T4 T5 T6 T7 T8 T9 ⊢
  revert T1 T2 T3 T4 T5 T6 T7 T8 T9
  revert y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉
  simp only [forall_const]
  decide

theorem good_01011 : Good (e72 0 1 0 1 0 0 1 0 0) := by
  intro y T
  have T1 := T 1 0 0 0 0 0 0 0 0
  have T2 := T 0 1 0 0 0 0 0 0 0
  have T3 := T 0 0 1 0 0 0 0 0 0
  have T4 := T 0 0 0 1 0 0 0 0 0
  have T5 := T 0 0 0 0 1 0 0 0 0
  have T6 := T 0 0 0 0 0 1 0 0 0
  have T7 := T 0 0 0 0 0 0 1 0 0
  have T8 := T 0 0 0 0 0 0 0 1 0
  have T9 := T 0 0 0 0 0 0 0 0 1
  clear T
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, hy⟩ := e72_surjective y
  subst hy
  rw [e72_zero]
  simp only [e72_mul_e72, DartLean.e72_eq_iff_params, mul_zero, zero_mul, mul_one, one_mul, add_zero,
    zero_add, true_and, and_true] at T1 T2 T3 T4 T5 T6 T7 T8 T9 ⊢
  revert T1 T2 T3 T4 T5 T6 T7 T8 T9
  revert y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉
  simp only [and_self_left, forall_const]
  decide

theorem good_00110 : Good (e72 0 0 1 1 0 0 0 0 0) := by
  intro y T
  have T1 := T 1 0 0 0 0 0 0 0 0
  have T2 := T 0 1 0 0 0 0 0 0 0
  have T3 := T 0 0 1 0 0 0 0 0 0
  have T4 := T 0 0 0 1 0 0 0 0 0
  have T5 := T 0 0 0 0 1 0 0 0 0
  have T6 := T 0 0 0 0 0 1 0 0 0
  have T7 := T 0 0 0 0 0 0 1 0 0
  have T8 := T 0 0 0 0 0 0 0 1 0
  have T9 := T 0 0 0 0 0 0 0 0 1
  clear T
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, hy⟩ := e72_surjective y
  subst hy
  rw [e72_zero]
  simp only [e72_mul_e72, DartLean.e72_eq_iff_params, mul_zero, zero_mul, mul_one, one_mul, add_zero,
    zero_add, true_and, and_true] at T1 T2 T3 T4 T5 T6 T7 T8 T9 ⊢
  revert T1 T2 T3 T4 T5 T6 T7 T8 T9
  revert y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉
  simp only [forall_const]
  decide

theorem good_00111 : Good (e72 0 0 1 1 0 0 1 0 0) := by
  intro y T
  have T1 := T 1 0 0 0 0 0 0 0 0
  have T2 := T 0 1 0 0 0 0 0 0 0
  have T3 := T 0 0 1 0 0 0 0 0 0
  have T4 := T 0 0 0 1 0 0 0 0 0
  have T5 := T 0 0 0 0 1 0 0 0 0
  have T6 := T 0 0 0 0 0 1 0 0 0
  have T7 := T 0 0 0 0 0 0 1 0 0
  have T8 := T 0 0 0 0 0 0 0 1 0
  have T9 := T 0 0 0 0 0 0 0 0 1
  clear T
  obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, y₇, y₈, y₉, hy⟩ := e72_surjective y
  subst hy
  rw [e72_zero]
  simp only [e72_mul_e72, DartLean.e72_eq_iff_params, mul_zero, zero_mul, mul_one, one_mul, add_zero,
    zero_add, true_and, and_true] at T1 T2 T3 T4 T5 T6 T7 T8 T9 ⊢
  revert T1 T2 T3 T4 T5 T6 T7 T8 T9
  revert y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ y₉
  simp only [forall_const]
  decide

theorem good_of_idem (a b c d r : ZMod 2) (hf : IsIdempotentElem (e72 a b c d 0 0 r 0 0)) :
    Good (e72 a b c d 0 0 r 0 0) := by
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  unfold IsIdempotentElem at hf
  rw [e72_mul_e72, DartLean.e72_eq_iff_params] at hf
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;>
    rcases h01 c with rfl | rfl <;> rcases h01 d with rfl | rfl <;>
    rcases h01 r with rfl | rfl <;>
    first
    | exact absurd hf (by decide)
    | with_reducible exact good_00000
    | with_reducible exact good_00001
    | with_reducible exact good_10010
    | with_reducible exact good_10011
    | with_reducible exact good_10000
    | with_reducible exact good_10001
    | with_reducible exact good_00010
    | with_reducible exact good_00011
    | with_reducible exact good_11000
    | with_reducible exact good_11001
    | with_reducible exact good_10100
    | with_reducible exact good_10101
    | with_reducible exact good_01010
    | with_reducible exact good_01011
    | with_reducible exact good_00110
    | with_reducible exact good_00111

/-- The diagonal case: in `f R f` for `f = e72 a b c d 0 0 r 0 0` idempotent, a central element is
`0` or `f`. -/
theorem diag_case (a b c d r : ZMod 2) (hf : IsIdempotentElem (e72 a b c d 0 0 r 0 0)) :
    cornerCenter (e72 a b c d 0 0 r 0 0) ⊆ centerCorner (e72 a b c d 0 0 r 0 0) := by
  rintro _ ⟨⟨y, rfl⟩, hcomm⟩
  rcases good_of_idem a b c d r hf y (fun b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ => hcomm _ ⟨_, rfl⟩)
    with h | h
  · exact ⟨0, Set.zero_mem_center, by
      beta_reduce
      rw [h, mul_zero, zero_mul]⟩
  · exact ⟨1, Set.one_mem_center, by
      beta_reduce
      rw [h, mul_one, hf.eq]⟩

end R_72

open R_72 R_72 in
/-- **`PROP_000144` (compressible) for `RING_000072`.** -/
@[dart_ring_property]
theorem P_144_R_72 : P_144 R_72 := by
  intro e he
  refine Set.Subset.antisymm ?_ (centerCorner_subset_cornerCenter he)
  obtain ⟨a, b, c, d, p, q, r, s, t, rfl⟩ := e72_surjective e
  set e' : R_72 := e72 a b c d p q r s t with he'
  set f : R_72 := e72 a b c d 0 0 r 0 0 with hfdef
  have hz : ∀ z : ZMod 2, z + z = 0 := by decide
  have hf : IsIdempotentElem f := by
    have h := he.eq
    change e72 a b c d p q r s t * e72 a b c d p q r s t = e72 a b c d p q r s t at h
    change e72 a b c d 0 0 r 0 0 * e72 a b c d 0 0 r 0 0 = e72 a b c d 0 0 r 0 0
    rw [e72_mul_e72] at h ⊢
    obtain ⟨h1, h2, h3, h4, -, -, h7, -, -⟩ := e72_inj h
    rw [DartLean.e72_eq_iff_params]
    refine ⟨h1, h2, h3, h4, by simp, by simp, h7, by simp, by simp⟩
  have hn : e' + f ∈ J_72 := ⟨p, q, s, t, by
    change e72 a b c d p q r s t + e72 a b c d 0 0 r 0 0 = _
    rw [e72_add, DartLean.e72_eq_iff_params]
    exact ⟨hz a, hz b, hz c, hz d, add_zero p, add_zero q, hz r, add_zero s, add_zero t⟩⟩
  set u : R_72 := 1 + (e' + f) with hu
  have huu : u * u = 1 := by
    have h : u * u = 1 + ((e' + f) + (e' + f)) + (e' + f) * (e' + f) := by rw [hu]; noncomm_ring
    rw [h, add_self, J_72_mul_eq_zero hn hn, add_zero, add_zero]
  have heu : e' * u = u * f := by
    have h1 : e' * u = (e' + e' * e') + e' * f := by rw [hu]; noncomm_ring
    have h2 : u * f = (f + f * f) + e' * f := by rw [hu]; noncomm_ring
    rw [h1, h2, he.eq, hf.eq, add_self, add_self]
  have he_eq : e' = u * f * u := by
    rw [← heu, mul_assoc, huu, mul_one]
  set U : R_72ˣ := ⟨u, u, huu, huu⟩
  have hconj : PowerSeriesCompressible.conjEquiv U f = e' := by
    rw [PowerSeriesCompressible.conjEquiv_apply, he_eq]
    rfl
  rw [← hconj, ← DartLean.image_cornerCenter', ← DartLean.image_centerCorner']
  exact Set.image_mono (diag_case a b c d r hf)

end DartLean
