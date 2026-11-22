module

public import DartLean.Slop.Rings.R_150.Def
public import DartLean.Slop.Products.IdempotentsPi
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Triangular.TriangularRing

@[expose] public section

namespace DartLean

/-- The idempotents of `ℤ_2 × ℤ_5` are the four pairs with coordinates in `{0, 1}`. -/
theorem R_150_mem_idempotents_iff (x : R_150) :
    x ∈ idempotents R_150 ↔ (x.1 = 0 ∨ x.1 = 1) ∧ (x.2 = 0 ∨ x.2 = 1) := by
  change x * x = x ↔ _
  rw [Prod.ext_iff, Prod.fst_mul, Prod.snd_mul]
  exact and_congr (isIdempotentElem_iff_of_noZeroDivisors (a := x.1))
    (isIdempotentElem_iff_of_noZeroDivisors (a := x.2))

/-- `idempotents R_150` as a set (`R_150_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_150_idempotents_eq :
    (idempotents R_150 : Set R_150) = {x : R_150 | (x.1 = 0 ∨ x.1 = 1) ∧ (x.2 = 0 ∨ x.2 = 1)} :=
  Set.ext fun y => R_150_mem_idempotents_iff (x := y)

@[dart_ring_fact]
theorem R_150_units_eq : units R_150 = {x | ‖x.1‖ = 1 ∧ ‖x.2‖ = 1} := by
  ext x
  exact Prod.isUnit_iff.trans (and_congr PadicInt.isUnit_iff PadicInt.isUnit_iff)

@[dart_ring_fact]
theorem R_150_zeroDivisors_eq : zeroDivisors R_150 = {x | x.1 = 0 ∨ x.2 = 0} := by
  ext x
  exact mem_zeroDivisors_prod_iff.trans
    (or_congr mem_zeroDivisors_iff_eq_zero mem_zeroDivisors_iff_eq_zero)

/-- **`J(ℤ_2 × ℤ_5)`**: `(2) × (5)`. -/
theorem R_150_mem_jacobson_iff (x : R_150) :
    x ∈ Ring.jacobson R_150 ↔ (2 : PadicInt 2) ∣ x.1 ∧ (5 : PadicInt 5) ∣ x.2 := by
  refine (mem_jacobson_prod_iff (A := PadicInt 2) (B := PadicInt 5) (p := x)).trans ?_
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2 : Ring.jacobson (PadicInt 2) = Ideal.span {(2 : PadicInt 2)} := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact_mod_cast PadicInt.maximalIdeal_eq_span_p (p := 2)
  have h5 : Ring.jacobson (PadicInt 5) = Ideal.span {(5 : PadicInt 5)} := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact_mod_cast PadicInt.maximalIdeal_eq_span_p (p := 5)
  rw [h2, h5, Ideal.mem_span_singleton, Ideal.mem_span_singleton]

/-- `Ring.jacobson R_150` as a set (`R_150_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_150_jacobson_eq :
    (Ring.jacobson R_150 : Set R_150) =
      {x : R_150 | (2 : PadicInt 2) ∣ x.1 ∧ (5 : PadicInt 5) ∣ x.2} :=
  Set.ext fun y => R_150_mem_jacobson_iff (x := y)

end DartLean
