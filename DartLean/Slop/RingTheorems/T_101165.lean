module

public import DartLean.RingTheorems.T_14
public import DartLean.RingTheorems.T_161
public import DartLean.Slop.Injectivity.FIPrimeSDI
public import DartLean.Slop.RingTheorems.T_206
public import DartLean.Slop.RingTheorems.T_272
public import DartLean.Slop.RingTheorems.T_571
public import DartLean.Slop.RingTheorems.T_101353

@[expose] public section

universe u

namespace DartLean

/-! # `T_101165` — simple ∧ FI-injective (left) ⟹ self-injective (left)

**Citation.** No published source is known.

**Proof** (left-handed).  Split on whether `R` is left uniform (`P_105.left`).
1. Not left uniform: a simple ring is top simple (`T_206`), so `T_101353` applies.
2. Left uniform: a simple ring is left nonsingular (`T_571_left`), so FI-injectivity on
   `R a → R` gives every `a ≠ 0` a right inverse (`FIPrimeSDI.exists_mul_eq_one_of_uniform`).
   If `a c = 1` and `c d = 1` then `a = d`, so `c a = 1` and `R` is a division ring, hence
   semisimple (`T_14`, `T_161`) and self-injective (`T_272_forward`).

Simplicity cannot be weakened to primeness (`ℚ·1 +` finite-rank operators is prime,
FI-injective, not self-injective). -/

variable {R : Type u} [Ring R]

/-- **`T_101165`**: `PROP_000003 ∧ PROP_000108 (left) ⟹ PROP_000080 (left)`. -/
@[dart_ring_theorem]
theorem T_101165 : P_3 R ∧ P_108.left R → P_80.left R := fun ⟨hs, hfi⟩ => by
  by_cases hu : P_105.left R
  swap
  · exact T_101353 ⟨(T_206.mp hs).2, hfi, hu⟩
  have := hu.1
  have hinv : ∀ a : R, a ≠ 0 → ∃ c, a * c = 1 := fun a ha =>
    FIPrimeSDI.exists_mul_eq_one_of_uniform (T_571_left hs) hfi hu.2 ha
  refine (T_272_forward (T_161 (T_14 ⟨hu.1, fun a ha => ?_⟩))).2
  obtain ⟨c, hc⟩ := hinv a ha
  obtain ⟨d, hd⟩ := hinv c (by rintro rfl; simp at hc)
  have had : a = d := by rw [← mul_one a, ← hd, ← mul_assoc, hc, one_mul]
  exact ⟨⟨a, c, hc, by rw [had, hd]⟩, rfl⟩

/-- Mirror of **T_101165**: `PROP_000003 ∧ PROP_000108 (right) ⟹ PROP_000080 (right)`. -/
theorem T_101165_right : P_3 R ∧ P_108.right R → P_80.right R := fun ⟨hs, hfi⟩ =>
  T_101165 ⟨P_3.symmetric hs, hfi⟩

end DartLean
