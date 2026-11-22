module

public import DartLean.RingProperties.P_57.Def
public import DartLean.RingProperties.P_59.Def
public import DartLean.RingProperties.P_61.Def
public import DartLean.RingProperties.P_151.Def
public import DartLean.Slop.RingProperties.P_58.Def
public import DartLean.Slop.RingTheorems.T_100600

@[expose] public section

universe u

namespace DartLean

/-! # `T_100571` — Pythagorean ∧ perfect ∧ ¬ordered field ⟹ quadratically closed field

**Strengthened** from *periodic ∧ Pythagorean field ⟹ quadratically closed field*
(`0:151 ∧ 0:59 ⟹ 0:57`), which is recovered as `T_100571_of_periodic`: a periodic field is perfect
(`DartLean.T_100600`, entry `T_100600`) and not orderable (already derivable in DaRT).

**Proof.**  Let `K` be a perfect Pythagorean field with no field ordering.
* `char K = 2`: `K` perfect makes Frobenius `y ↦ y²` onto, so every element is a square.
* `char K ≠ 2`: by the Artin–Schreier criterion (proved here,
  `PythagoreanFieldHelpers.exists_linearOrder_of_not_isSumSq_neg_one`, by Zorn on preorderings) a
  non-orderable field has `-1` a sum of squares; Pythagorean makes it a square `s²`; then
  `x = ((x + 1) / 2)² + (s (x - 1) / 2)²` is a square.

The `char ≠ 2` case is the classical "a nonreal Pythagorean field is quadratically closed"
(T. Y. Lam, *Introduction to Quadratic Forms over Fields*, GSM 67, AMS 2005, Ch. VIII §4, p. 255:
"if a pythagorean field F is nonreal, ... F is in fact a quadratically closed field"; also Thm VIII.4.1(2)),
recorded as the row's citation; the characteristic `2` case adds nothing material.  Perfectness
is needed only in characteristic `2`, where every field is Pythagorean (`a² + b² = (a + b)²`):
`𝔽₂(t)` is Pythagorean, non-orderable and not quadratically closed.  Non-orderability is needed:
`ℝ` is Pythagorean and perfect.  The converse fails (a quadratic closure of `𝔽₃(t)` is not perfect).
-/

open PythagoreanFieldHelpers

variable {R : Type u} [Ring R]

/-- **T_100571**: *Pythagorean ∧ perfect ∧ not ordered field ⟹ quadratically closed field.* -/
@[dart_ring_theorem]
theorem T_100571 : P_59 R ∧ P_61 R ∧ ¬ P_58 R → P_57 R := by
  rintro ⟨⟨hf, hpy⟩, ⟨_, hperf⟩, h58⟩
  let := hf.toField
  exact ⟨hf, exists_mul_self_of_pythagorean hpy (fun ⟨lo, hlo⟩ => h58 ⟨hf, lo, hlo⟩)⟩

/-- The weaker form: *periodic ∧ Pythagorean field ⟹ quadratically closed field.* -/
theorem T_100571_of_periodic : P_151 R ∧ P_59 R → P_57 R := by
  rintro ⟨h151, h59⟩
  have hf := h59.1
  refine T_100571 ⟨h59, DartLean.T_100600 ⟨h151, hf⟩, ?_⟩
  rintro ⟨hf', lo, hlo⟩
  let := hf'.toField
  exact not_exists_linearOrder_of_periodic h151 ⟨lo, hlo⟩

end DartLean
