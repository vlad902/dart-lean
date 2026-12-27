module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.Algebra.Module.Injective.PrincipalIdealRing
public import TauCeti.Algebra.Module.Injective.SelfInjective

@[expose] public section

universe u

namespace DartLean

/-! # `ZMod n` is a self-injective ring

`ℤ/nℤ` is self-injective because it is a principal ideal domain modulo a nonzero ideal
(`Module.Injective.quotient_self`), transported along `Int.quotientSpanNatEquivZMod`. The
double-annihilator criterion is `TauCeti.dvd_iff_forall_mul_eq_zero_imp_mul_eq_zero`.

The consequence used downstream is `zmod_injective`, feeding `MP_6_P_80` (self-injectivity is
stable under arbitrary products) for `RING_000179 = ∏_i ℤ/(2^i)`. -/

/-- **`ZMod n` is injective as a module over itself.** -/
theorem zmod_injective (n : ℕ) [NeZero n] : Module.Injective (ZMod n) (ZMod n) := by
  have hI : Ideal.span ({(n : ℤ)} : Set ℤ) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast NeZero.ne n
  let : Module.Injective (ℤ ⧸ Ideal.span {(n : ℤ)}) (ℤ ⧸ Ideal.span {(n : ℤ)}) :=
    Module.Injective.quotient_self hI
  exact Module.Injective.of_ringEquiv (Int.quotientSpanNatEquivZMod n)
    (Int.quotientSpanNatEquivZMod n).toSemilinearEquiv

/-- **`ZMod n` satisfies Baer's criterion over itself.** -/
theorem zmod_baer (n : ℕ) [NeZero n] : Module.Baer (ZMod n) (ZMod n) :=
  Module.Baer.of_injective (zmod_injective n)

/-- **The double-annihilator property of `ZMod n`.**  If every `r` killing `a` also kills `b`,
then `a ∣ b`. -/
theorem zmod_dvd_of_ann_le {n : ℕ} [NeZero n] {a b : ZMod n}
    (h : ∀ r : ZMod n, r * a = 0 → r * b = 0) : a ∣ b := by
  let : Module.Injective (ZMod n) (ZMod n) := zmod_injective n
  exact (TauCeti.dvd_iff_forall_mul_eq_zero_imp_mul_eq_zero (R := ZMod n)).mpr h

end DartLean
