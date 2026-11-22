module

public import DartLean.Slop.Rings.R_9.Def
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace DartLean

/-! # `R_9` by the Chinese Remainder Theorem: a finite product of prime fields

`R_9 prm = ZMod prm.n` for a squarefree `n`, so Mathlib's CRT decomposition `ZMod.equivPi`
(`ZMod n ≃+* Π p ∈ n.primeFactors, ZMod (p ^ n.factorization p)`) has every exponent equal to `1`
(`Nat.factorization_eq_one_of_squarefree`), collapsing each factor to the prime field `ZMod p`.

This is the shared engine behind `R_9`'s `P_5` (semisimple), `P_116` (regular) and `P_139`
(universally Japanese) cells: each is a finite-product-transfer fact, and each prime factor is a
field, for which the base case is already free. -/

namespace R_9

variable {prm : R_9.Param}

instance factPrimeOfMemPrimeFactors (p : prm.n.primeFactors) : Fact (p : ℕ).Prime :=
  ⟨Nat.prime_of_mem_primeFactors p.property⟩

theorem factorization_eq_one (p : prm.n.primeFactors) : prm.n.factorization p = 1 :=
  Nat.factorization_eq_one_of_squarefree prm.squarefree (Nat.prime_of_mem_primeFactors p.property)
    (Nat.dvd_of_mem_primeFactors p.property)

/-- **The CRT decomposition of `R_9`**: `ZMod n ≃+* Π p ∈ n.primeFactors, ZMod p`, `n` squarefree.
Each factor `ZMod p` is a field (`factPrimeOfMemPrimeFactors`). -/
noncomputable def crtEquiv (prm : R_9.Param) :
    R_9 prm ≃+* Π p : prm.n.primeFactors, ZMod (p : ℕ) :=
  (ZMod.equivPi prm.n prm.squarefree.ne_zero).trans
    (RingEquiv.piCongrRight fun p => ZMod.ringEquivCongr (by rw [factorization_eq_one p, pow_one]))

theorem nonempty_primeFactors (prm : R_9.Param) : Nonempty prm.n.primeFactors := by
  obtain ⟨p, _, hp, _, _, hpn, _⟩ := prm.two_primes
  exact ⟨⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, prm.squarefree.ne_zero⟩⟩⟩

instance : Nonempty prm.n.primeFactors := nonempty_primeFactors prm

end R_9

end DartLean
