module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Rat.Floor

@[expose] public section

universe u

namespace DartLean

/-! # The unbounded-period witness family `∏_{p prime} 𝔽_p`

Shared infrastructure for the `MP_5`/`MP_6` (finite / arbitrary products) column,
used by `PROP_000151` (periodic ring: `∀ x, ∃ n > 1, xⁿ = x`).

Every finite field `𝔽_p` is periodic with exponent `p` (`ZMod.pow_card`), and the exponents can be
combined over a *finite* index set (see `P_151`'s `MP_5`).  Over the **primes** they cannot: in
`∏_p 𝔽_p` the constant tuple `(2, 2, 2, …)` satisfies `xⁿ = x` only if `p ∣ 2ⁿ - 2` for *every*
prime `p`, and `2ⁿ - 2` is a fixed positive number once `n > 1`, so any prime exceeding it refutes
the equation.

Note this needs no primitive roots or cyclic-group theory: it is the single element `2`, and
`Nat.exists_infinite_primes`, that does all the work.
-/

namespace R_101640

/-- The index type: the primes, in `Type u`. -/
abbrev PrimeIdx : Type u := ULift.{u} {p : ℕ // p.Prime}

instance : Nonempty PrimeIdx.{u} := ⟨ULift.up ⟨2, Nat.prime_two⟩⟩

/-- `𝔽_p` for the `p`-th index, in `Type u`. -/
abbrev PrimeFactor (i : PrimeIdx.{u}) : Type u := ULift.{u} (ZMod i.down.val)

/-- `∏_{p prime} 𝔽_p` written as a literal dependent product over `Type u`. -/
abbrev PrimeProd : Type u := ∀ i : PrimeIdx.{u}, PrimeFactor.{u} i

/-- The constant tuple `(2, 2, 2, …)`. -/
def twoTuple : PrimeProd.{u} := fun _ => ULift.up 2

/-- **Every `𝔽_p` is periodic**, with exponent `p > 1`. -/
theorem periodic_primeFactor (i : PrimeIdx.{u}) (x : PrimeFactor.{u} i) :
    ∃ n : ℕ, 1 < n ∧ x ^ n = x := by
  have : Fact i.down.val.Prime := ⟨i.down.property⟩
  refine ⟨i.down.val, i.down.property.one_lt, ?_⟩
  apply ULift.down_injective
  simp

/-- **`∏_{p prime} 𝔽_p` is not periodic.**  For `n > 1`, `2ⁿ = 2` in every `𝔽_p` would make each
prime divide the fixed positive number `2ⁿ - 2`; a prime larger than it cannot. -/
theorem not_periodic_twoTuple : ¬ ∃ n : ℕ, 1 < n ∧ twoTuple.{u} ^ n = twoTuple.{u} := by
  rintro ⟨n, hn, hpow⟩
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (2 ^ n - 1)
  have hcoord := congrFun hpow (ULift.up ⟨q, hqp⟩)
  have hz : ((2 : ZMod q)) ^ n = (2 : ZMod q) := by
    simpa [twoTuple] using congrArg ULift.down hcoord
  have hcast : (((2 : ℕ) ^ n : ℕ) : ZMod q) = ((2 : ℕ) : ZMod q) := by push_cast; simpa using hz
  have hmod : (2 : ℕ) ≡ 2 ^ n [MOD q] := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hcast).symm
  have hle : (2 : ℕ) ≤ 2 ^ n := by
    calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdvd : q ∣ 2 ^ n - 2 := (Nat.modEq_iff_dvd' hle).mp hmod
  have hpos : 0 < 2 ^ n - 2 := by
    have : (4 : ℕ) ≤ 2 ^ n := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have := Nat.le_of_dvd hpos hdvd
  omega

end R_101640

end DartLean
