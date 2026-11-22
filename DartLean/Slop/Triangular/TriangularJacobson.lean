module

public import DartLean.Slop.Triangular.TriangularRing
public import DartLean.Slop.Radicals.FiniteRingData

/-! # Jacobson radical of triangular rings

`TrivSqZeroExt.mem_primeRadical_iff_of_isReduced` computes the prime radical of a trivial
square-zero extension of a reduced ring. `Triangular.mem_jacobson_iff'` gives the Jacobson radical
of `Triangular A B N` diagonal-wise, and `Triangular.mem_jacobson_iff_of_jacobson_eq_bot` and
`Triangular.mem_primeRadical_iff_of_jacobson_eq_bot` identify both radicals with `{p | p.fst = 0}`
when `J(A) = J(B) = 0`.
-/

@[expose] public section

namespace DartLean

namespace TrivSqZeroExt

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M]

/-- **Over a reduced base the prime radical of a trivial square-zero extension is the square-zero
ideal `{x | x.fst = 0}`**: it is nil, so it lies in the prime radical, while prime-radical
elements are nilpotent and so have nilpotent, hence zero, `fst`. -/
theorem mem_primeRadical_iff_of_isReduced [IsReduced R] {x : TrivSqZeroExt R M} :
    x ∈ primeRadical (TrivSqZeroExt R M) ↔ x.fst = 0 := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := isNilpotent_of_mem_primeRadical hx
    have : (x.fst) ^ n = 0 := by
      have := congrArg TrivSqZeroExt.fst hn
      rwa [TrivSqZeroExt.fst_pow, TrivSqZeroExt.fst_zero] at this
    exact IsReduced.eq_zero _ ⟨n, this⟩
  · intro hx
    have hI : (RingHom.ker (fstRingHom R M)) ^ 2 = ⊥ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_one, eq_bot_iff,
        Ideal.mul_le]
      intro r hr s hs
      rw [RingHom.mem_ker, fstRingHom_apply] at hr hs
      rw [Ideal.mem_bot]
      refine TrivSqZeroExt.ext ?_ ?_
      · simp [hr, hs]
      · simp [TrivSqZeroExt.snd_mul, hr, hs]
    exact mem_primeRadical_of_pow_eq_bot hI (x := x) (by rw [RingHom.mem_ker, fstRingHom_apply]; exact hx)

end TrivSqZeroExt

namespace Triangular

variable {A B N : Type*} [Ring A] [Ring B] [AddCommGroup N]
variable [Module A N] [Module Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]

/-- **`J([[A, N], [0, B]]) = [[J(A), N], [0, J(B)]]`.** -/
theorem mem_jacobson_iff' {p : Triangular A B N} :
    p ∈ Ring.jacobson (Triangular A B N) ↔
      p.fst.1 ∈ Ring.jacobson A ∧ p.fst.2 ∈ Ring.jacobson B := by
  rw [TrivSqZeroExt.mem_jacobson_iff, mem_jacobson_prod_iff]

/-- Over semiprimitive diagonal blocks, `J` is the strictly upper triangular part. -/
theorem mem_jacobson_iff_of_jacobson_eq_bot (hA : Ring.jacobson A = ⊥) (hB : Ring.jacobson B = ⊥)
    {p : Triangular A B N} : p ∈ Ring.jacobson (Triangular A B N) ↔ p.fst = 0 := by
  have := TrivSqZeroExt.coe_jacobson_eq_of_jacobson_eq_bot (R := A × B)
    (M := TriBimod A B N) (jacobson_prod_eq_bot hA hB)
  exact Set.ext_iff.mp this p

/-- Over semiprimitive diagonal blocks, the prime radical is the strictly upper triangular part
(`J` is nilpotent). -/
theorem mem_primeRadical_iff_of_jacobson_eq_bot (hA : Ring.jacobson A = ⊥)
    (hB : Ring.jacobson B = ⊥) {p : Triangular A B N} :
    p ∈ primeRadical (Triangular A B N) ↔ p.fst = 0 := by
  have hJ : IsNilpotent (Ring.jacobson (Triangular A B N)) :=
    TrivSqZeroExt.isNilpotent_jacobson_of_jacobson_eq_bot (R := A × B)
      (M := TriBimod A B N) (jacobson_prod_eq_bot hA hB)
  rw [← mem_jacobson_iff_of_jacobson_eq_bot hA hB, ← SetLike.mem_coe,
    primeRadical_eq_jacobson_of_isNilpotent hJ, SetLike.mem_coe]

end Triangular

end DartLean
