module

public import DartLean.Slop.OreExtension.DifferentialPolynomial

@[expose] public section

namespace DartLean

universe u v

/-! # The universal property of the differential polynomial ring `k[x; d]`

`DartLean/Slop/OreExtension/DifferentialPolynomial.lean` builds `k[x; d]` (`DiffPoly d`) from scratch, without
a universal property.  This file supplies it: for a ring hom `f : k →+* S` and an element `Y : S`
with `Y · f(a) = f(a) · Y + f(d a)`, there is a unique ring hom `k[x; d] →+* S` extending `f` and
sending `x ↦ Y` (`DiffPoly.lift`, `DiffPoly.ringHom_ext`).

The proof is the usual one: `Σ aₙ xⁿ ↦ Σ f(aₙ) Yⁿ` is additive, intertwines left multiplication by
a constant `a` with `f(a) · -` and left multiplication by `x` (the operator `Xop d`) with `Y · -`
— the latter is exactly the hypothesis on `Y` — and `act d p` is built from these two. -/

namespace DiffPoly

variable {k : Type u} [Ring k] {d : RingDerivation k} {S : Type v} [Ring S]

section Lift

variable (f : k →+* S) (Y : S)

/-- `Σ aₙ xⁿ ↦ Σ f(aₙ) Yⁿ`, as an additive map on the underlying `ℕ →₀ k`. -/
noncomputable def liftAdd : (ℕ →₀ k) →+ S :=
  Finsupp.liftAddHom fun n => (AddMonoidHom.mulRight (Y ^ n)).comp f.toAddMonoidHom

@[simp] theorem liftAdd_single (n : ℕ) (a : k) :
    liftAdd f Y (Finsupp.single n a) = f a * Y ^ n := by
  simp [liftAdd]

theorem liftAdd_lmul (a : k) (p : ℕ →₀ k) : liftAdd f Y (lmul a p) = f a * liftAdd f Y p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | single n b => rw [lmul_single, liftAdd_single, liftAdd_single, map_mul, mul_assoc]

variable {f Y}
variable (hY : ∀ a : k, Y * f a = f a * Y + f (d a))
include hY

theorem liftAdd_Xop (p : ℕ →₀ k) : liftAdd f Y (Xop d p) = Y * liftAdd f Y p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | single n b =>
    rw [Xop_single, map_add, liftAdd_single, liftAdd_single, liftAdd_single, ← mul_assoc, hY,
      add_mul, pow_succ', mul_assoc]

theorem liftAdd_Xop_pow (m : ℕ) (p : ℕ →₀ k) :
    liftAdd f Y ((Xop d ^ m) p) = Y ^ m * liftAdd f Y p := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', end_mul_apply, liftAdd_Xop hY, ih, ← mul_assoc, ← pow_succ']

theorem liftAdd_act (p q : ℕ →₀ k) :
    liftAdd f Y (act d p q) = liftAdd f Y p * liftAdd f Y q := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p₁ p₂ h₁ h₂ => rw [act_right_distrib, map_add, h₁, h₂, map_add, add_mul]
  | single n a =>
    rw [act_single, end_mul_apply, liftAdd_lmul, liftAdd_Xop_pow hY, liftAdd_single, mul_assoc]

variable (f Y) in
/-- **The universal property**: the ring hom `k[x; d] →+* S` extending `f` with `x ↦ Y`. -/
noncomputable def lift : DiffPoly d →+* S where
  toFun p := liftAdd f Y p
  map_one' := by
    change liftAdd f Y (Finsupp.single 0 1) = 1
    simp
  map_mul' p q := liftAdd_act hY p q
  map_zero' := map_zero _
  map_add' := map_add _

@[simp] theorem lift_C (a : k) : lift f Y hY (C d a) = f a := by
  change liftAdd f Y (Finsupp.single 0 a) = f a
  simp

@[simp] theorem lift_X : lift f Y hY (X d) = Y := by
  change liftAdd f Y (Finsupp.single 1 1) = Y
  simp

end Lift

/-- Two ring homs out of `k[x; d]` agreeing on the constants and on `x` are equal. -/
theorem ringHom_ext {φ ψ : DiffPoly d →+* S} (hC : ∀ a, φ (C d a) = ψ (C d a))
    (hX : φ (X d) = ψ (X d)) : φ = ψ := by
  have h : ∀ (n : ℕ) (a : k), φ (monomial d n a) = ψ (monomial d n a) := fun n a => by
    rw [monomial_eq, map_mul, map_mul, map_pow, map_pow, hC, hX]
  have hadd : (φ.toAddMonoidHom : (ℕ →₀ k) →+ S) = ψ.toAddMonoidHom :=
    Finsupp.addHom_ext fun n a => h n a
  exact RingHom.ext fun p => DFunLike.congr_fun hadd p

end DiffPoly

end DartLean
