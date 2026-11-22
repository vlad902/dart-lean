module

public import DartLean.Slop.Idealization.SkewSquareZero
public import DartLean.Slop.Idealization.TrivSqZeroExtLocal
public import DartLean.Slop.Socle.LoewyLocal
public import DartLean.Slop.Triangular.TriangularRing

@[expose] public section

universe u

namespace DartLean

namespace SkewSquareZero

/-! # Loewy length of `Dual k` and its opposite is `2`

For a field `k` with a `Multiplicative ℕ`-action, `Dual k = k ⋉ Twist k` is local with
`J = {x | fst x = 0}`, `J² = 0` and `J ≠ 0` (`pair 0 1`), so its Loewy length is `2` on both sides;
the same holds for any ring isomorphic to `Dual k` or `(Dual k)ᵐᵒᵖ`. -/

variable {k : Type u} [Field k] [MulSemiringAction (Multiplicative ℕ) k]

omit [MulSemiringAction (Multiplicative ℕ) k] in
theorem jacobson_field_eq_bot : Ring.jacobson k = ⊥ :=
  le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le

theorem dual_jacobson_sq_eq_bot : Ring.jacobson (Dual k) ^ 2 = ⊥ := by
  rw [jacobson_sq_eq_mul, eq_bot_iff, Submodule.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  have hx' : TrivSqZeroExt.fst x = 0 := by
    have := (TrivSqZeroExt.mem_jacobson_iff.mp hx)
    rwa [jacobson_field_eq_bot, Ideal.mem_bot] at this
  have hy' : TrivSqZeroExt.fst y = 0 := by
    have := (TrivSqZeroExt.mem_jacobson_iff.mp hy)
    rwa [jacobson_field_eq_bot, Ideal.mem_bot] at this
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_mul, hx', zero_mul, TrivSqZeroExt.fst_zero]
  · rw [TrivSqZeroExt.snd_mul, hx', hy', TrivSqZeroExt.snd_zero]
    simp

theorem dual_jacobson_ne_bot : Ring.jacobson (Dual k) ≠ ⊥ := by
  intro h
  have hmem : pair (0 : k) 1 ∈ Ring.jacobson (Dual k) := by
    rw [TrivSqZeroExt.mem_jacobson_iff, jacobson_field_eq_bot, Ideal.mem_bot]
    rfl
  rw [h, Ideal.mem_bot] at hmem
  exact one_ne_zero (pair_eq_zero_iff.mp hmem).2

theorem dual_loewyLengthLeft_eq : loewyLengthLeft (Dual k) = 2 :=
  loewyLengthLeft_eq_two_of_isLocalRing dual_jacobson_sq_eq_bot dual_jacobson_ne_bot

theorem dual_loewyLengthRight_eq : loewyLengthRight (Dual k) = 2 := by
  have : IsLocalRing (Dual k) := inferInstance
  exact loewyLengthRight_eq_two_of_P_24 (T_96 (R := Dual k) ‹_›).1 dual_jacobson_sq_eq_bot
    dual_jacobson_ne_bot

/-- Any ring isomorphic to `(Dual k)ᵐᵒᵖ` has left Loewy length `2`. -/
theorem loewyLengthLeft_eq_two_of_equivOpDual {S : Type u} [Ring S] (e : S ≃+* (Dual k)ᵐᵒᵖ) :
    loewyLengthLeft S = 2 :=
  (loewyLengthLeft_ringEquiv e).trans dual_loewyLengthRight_eq

/-- Any ring isomorphic to `(Dual k)ᵐᵒᵖ` has right Loewy length `2`. -/
theorem loewyLengthRight_eq_two_of_equivOpDual {S : Type u} [Ring S] (e : S ≃+* (Dual k)ᵐᵒᵖ) :
    loewyLengthRight S = 2 := by
  rw [loewyLengthRight_ringEquiv e, loewyLengthRight_eq_loewyLengthLeft_op,
    loewyLengthLeft_ringEquiv (RingEquiv.opOp (Dual k)).symm]
  exact dual_loewyLengthLeft_eq

end SkewSquareZero

end DartLean
