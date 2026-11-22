module

public import DartLean.Attributes
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open Polynomial

namespace DartLean

/-- DART `RING_000036`, the ring `ℤ + xℚ[x]`: the subring of `ℚ[x]` consisting of the polynomials
whose constant term is an integer.

Equivalently, the preimage of the prime subring `ℤ ⊆ ℚ` under the constant-coefficient ring
homomorphism `ℚ[x] →+* ℚ`. This is the classical `D + M` construction with `D = ℤ` and
`M = xℚ[x]`. -/
def R_36 : Subring (Polynomial ℚ) where
  carrier := {p : Polynomial ℚ | ∃ n : ℤ, p.coeff 0 = (n : ℚ)}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by push_cast [Polynomial.coeff_add, hm, hn]; ring⟩
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m * n, by push_cast [Polynomial.mul_coeff_zero, hm, hn]; ring⟩
  neg_mem' := by
    rintro a ⟨n, hn⟩
    exact ⟨-n, by push_cast [Polynomial.coeff_neg, hn]; ring⟩

theorem mem_R_36 {p : Polynomial ℚ} : p ∈ R_36 ↔ ∃ n : ℤ, p.coeff 0 = (n : ℚ) := Iff.rfl

theorem X_pow_mem_R_36 (n : ℕ) : (X : Polynomial ℚ) ^ n ∈ R_36 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp [Polynomial.coeff_X_pow, hn.ne]⟩

/-- `C q * X ∈ ℤ + xℚ[x]` for every rational `q`: the constant term is `0`. -/
theorem C_mul_X_mem_R_36 (q : ℚ) : Polynomial.C q * X ∈ R_36 := ⟨0, by simp⟩

instance : IsDomain R_36 := by unfold R_36; infer_instance

instance : Infinite R_36 :=
  Infinite.of_injective (fun n : ℕ ↦ (⟨X ^ n, X_pow_mem_R_36 n⟩ : R_36)) <| by
    intro m n h
    have hx : (X : Polynomial ℚ) ^ m = X ^ n := congrArg Subtype.val h
    simpa using congrArg Polynomial.natDegree hx

/-- Evaluation at a nonzero rational `a`, as a ring homomorphism out of `ℤ + xℚ[x]`. -/
noncomputable def evalHom_36 (a : ℚ) : R_36 →+* ℚ :=
  (Polynomial.evalRingHom a).comp R_36.subtype

theorem evalHom_36_surjective {a : ℚ} (ha : a ≠ 0) : Function.Surjective (evalHom_36 a) := by
  intro q
  refine ⟨⟨Polynomial.C (q / a) * X, C_mul_X_mem_R_36 _⟩, ?_⟩
  simp [evalHom_36, ha]

attribute [dart_ring] R_36

end DartLean
