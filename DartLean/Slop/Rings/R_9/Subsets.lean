module

public import DartLean.Slop.Rings.R_9.Def
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-- The unit/coprimality dictionary for `R_9`, stated for a general element (not just a `Nat`
cast): `x` is a unit iff `x.val` is coprime to `n`. -/
theorem R_9_isUnit_iff_coprime (prm : R_9.Param) (x : R_9 prm) :
    IsUnit x ↔ Nat.Coprime x.val prm.n := by
  conv_lhs => rw [← ZMod.natCast_rightInverse x]
  exact ZMod.isUnit_iff_coprime x.val prm.n

/-- **DART's `SUBSET_000002`** (units) for `RING_000009`: the cosets of integers coprime
to `n`. -/
@[dart_ring_fact]
theorem R_9_units_eq (prm : R_9.Param) :
    units (R_9 prm) = {x : R_9 prm | Nat.Coprime x.val prm.n} := by
  dsimp only [units]
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, R_9_isUnit_iff_coprime]

/-- **DART's `SUBSET_000009`** (zero divisors) for `RING_000009`: the cosets of integers *not*
coprime to `n`. A finite commutative ring's zero divisors are exactly its non-units
(`isUnit_iff_mem_nonZeroDivisors_of_finite`). -/
@[dart_ring_fact]
theorem R_9_zeroDivisors_eq (prm : R_9.Param) :
    zeroDivisors (R_9 prm) = {x : R_9 prm | ¬ Nat.Coprime x.val prm.n} := by
  have hfin : Finite (R_9 prm) := inferInstanceAs (Finite (ZMod prm.n))
  dsimp only [zeroDivisors]
  ext x
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← R_9_isUnit_iff_coprime,
    ← isUnit_iff_mem_nonZeroDivisors_of_finite]

/-- **Idempotents** of `ℤ/(n)`, `n` squarefree: `e` is idempotent iff for every prime `q ∣ n`,
`e ≡ 0` or `e ≡ 1 (mod q)`. -/
theorem R_9_mem_idempotents_iff (prm : R_9.Param) (e : R_9 prm) :
    e ∈ idempotents (R_9 prm) ↔
      ∀ q : ℕ, q.Prime → q ∣ prm.n → q ∣ ZMod.val (n := prm.n) e ∨
        q ∣ ZMod.val (n := prm.n) e - 1 := by
  have : NeZero prm.n := ⟨prm.squarefree.ne_zero⟩
  exact isIdempotentElem_zmod_iff_of_squarefree prm.squarefree e

/-- `idempotents (R_9 prm)` as a set (`R_9_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_9_idempotents_eq (prm : R_9.Param) :
    (idempotents (R_9 prm) : Set (R_9 prm)) =
      {e : R_9 prm | ∀ q : ℕ, q.Prime → q ∣ prm.n → q ∣ ZMod.val (n := prm.n) e ∨ q ∣ ZMod.val
        (n := prm.n) e - 1} :=
  Set.ext fun y => R_9_mem_idempotents_iff (e := y)

end DartLean
