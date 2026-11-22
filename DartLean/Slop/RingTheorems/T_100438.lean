module

public import DartLean.Slop.RingProperties.P_46.Def
public import DartLean.RingProperties.P_41.Def
public import DartLean.Slop.RingProperties.P_83.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100438` — a π-regular Dedekind-finite ring is co-Hopfian on both sides

**Citation.**  None: no published source was identified (`citation: []`); the argument is the
project's own (conjecture search, round 5).

**Statement vs entry.**  Exactly the entry: π-regular (`P_46`) ∧ Dedekind finite (`P_41`) ⟹
co-Hopfian on the left and on the right (`P_83`).

Proof (left-handed, `P_83.left`): let `y * a = 0 → y = 0`.  Then also `y * aⁿ = 0 → y = 0`.
π-regularity gives `n > 0` and `s` with `aⁿ s aⁿ = aⁿ`, so `(aⁿ s - 1) aⁿ = 0` and `aⁿ s = 1`.
Writing `aⁿ = a aⁿ⁻¹` (`n ≠ 0`), `a` has a right inverse `aⁿ⁻¹ s`, so is a unit by Dedekind
finiteness.  The right
version is the same argument in `Rᵐᵒᵖ`, both hypotheses being left–right symmetric. -/

variable {R : Type u} [Ring R]

/-- **Left-handed core of `T_100438`**: π-regular ∧ Dedekind finite ⟹ left co-Hopfian. -/
theorem P_83_left_of_P_46_of_P_41 (h46 : P_46 R) (h41 : P_41 R) : P_83.left R := by
  have : IsDedekindFiniteMonoid R := h41
  intro a ha
  obtain ⟨s, n, hn, hs⟩ := h46 a
  have hpow : ∀ y : R, y * a ^ n = 0 → y = 0 := by
    clear hs hn
    induction n with
    | zero => simp
    | succ k ih =>
      intro y hy
      exact ih y (ha _ (by rwa [mul_assoc, ← pow_succ]))
  have h1 : a ^ n * s = 1 := by
    have := hpow (a ^ n * s - 1) (by rw [sub_mul, one_mul, hs, sub_self])
    exact sub_eq_zero.mp this
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [show 0 + k + 1 = k + 1 by omega, pow_succ', mul_assoc] at h1
  exact IsUnit.of_mul_eq_one _ h1

/-- **T_100438**: a π-regular Dedekind-finite ring is co-Hopfian on the left and on the right. -/
@[dart_ring_theorem]
theorem T_100438 :
    P_46 R ∧ P_41 R → P_83.left R ∧ P_83.right R :=
  fun ⟨h46, h41⟩ => ⟨P_83_left_of_P_46_of_P_41 h46 h41,
    P_83_left_of_P_46_of_P_41 (P_46.symmetric h46) (P_41.symmetric h41)⟩

end DartLean
