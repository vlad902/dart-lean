module

public import DartLean.Slop.Rings.R_9.Def
public import DartLean.Slop.ChainConditions.CompositionLengthTriangular
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_9.Properties
public import DartLean.Slop.RingTheorems.T_545

@[expose] public section

namespace DartLean

/-- **DART's recorded cardinality `n` for `RING_000009`.** -/
@[dart_ring_fact]
theorem R_9_card_eq (prm : R_9.Param) : Cardinal.mk (R_9 prm) = prm.n := by
  rw [show (R_9 prm : Type) = ZMod prm.n from rfl, Cardinal.mk_fintype, ZMod.card]

/-- **DART's recorded (left) composition length `Ω(n)` for `RING_000009`**, `n` squarefree.  By
the CRT decomposition (`R_9.crtEquiv`), `R_9 = ∏ p ∈ n.primeFactors, ZMod p`, a finite product of
fields, so `length_pi_ring_of_fintype` gives `ℓ = ∑ p, 1 = n.primeFactors.card`; squarefree `n` has
every exponent in its factorization equal to `1`, so this sum of exponents is `Ω(n)`
(`ArithmeticFunction.cardFactors_eq_sum_factorization`). -/
@[dart_ring_fact]
theorem R_9_length_eq (prm : R_9.Param) :
    Module.length (R_9 prm) (R_9 prm) = ArithmeticFunction.cardFactors prm.n := by
  have hlen : Module.length (R_9 prm) (R_9 prm)
      = ∑ _p : prm.n.primeFactors, (1 : ℕ∞) := by
    rw [length_eq_of_ringEquiv (R_9.crtEquiv prm), length_pi_ring_of_fintype]
    exact Finset.sum_congr rfl fun p _ => length_self_eq_one_of_divisionRing (ZMod (p : ℕ))
  have hcard : prm.n.primeFactors.card = ArithmeticFunction.cardFactors prm.n := by
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
      Nat.support_factorization,
      Finset.sum_congr rfl fun p hp => Nat.factorization_eq_one_of_squarefree prm.squarefree
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
    simp
  rw [hlen, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_coe, hcard]

/-- **DART's recorded right composition length `Ω(n)` for `RING_000009`**: `R_9` is commutative,
so this transports from the left. -/
@[dart_ring_fact]
theorem R_9_length_op_eq (prm : R_9.Param) :
    Module.length (R_9 prm)ᵐᵒᵖ (R_9 prm)ᵐᵒᵖ = ArithmeticFunction.cardFactors prm.n := by
  rw [length_op_eq_length, R_9_length_eq]

/-- DART's `DIM_000001` (Krull dimension) for `RING_000009`: `0`. `R_9` is finite, hence
Artinian, and an Artinian commutative ring has every prime ideal maximal
(`IsArtinianRing.isMaximal_of_isPrime`). -/
@[dart_ring_fact]
theorem R_9_krullDim_eq (prm : R_9.Param) : ringClassicalKrullDim (R_9 prm) = 0 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have hfin : Finite (R_9 prm) := inferInstanceAs (Finite (ZMod prm.n))
  have hart : IsArtinianRing (R_9 prm) := isArtinian_of_finite
  have hdim : Ring.KrullDimLE 0 (R_9 prm) :=
    Ring.krullDimLE_zero_iff.mpr fun I _ => IsArtinianRing.isMaximal_of_isPrime I
  exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp hdim

/-! # `DIM_000006` (uniform dimension) for `RING_000009`

`R_9` (ℤ/(n), n squarefree with at least two prime factors) is semisimple, so its uniform dimension on each side is its composition length
(`T_545`, DaRT's `LOG_000545`). -/

/-- The left uniform dimension of `R_9` is its composition length. -/
@[dart_ring_fact]
theorem R_9_udim_eq (prm : R_9.Param) : udim (R_9 prm) (R_9 prm) = ArithmeticFunction.cardFactors prm.n := by
  exact_mod_cast (T_545 (P_5_R_9 prm)).symm.trans (R_9_length_eq prm)

/-- The right uniform dimension of `R_9` is its composition length. -/
@[dart_ring_fact]
theorem R_9_udim_op_eq (prm : R_9.Param) : udim (R_9 prm)ᵐᵒᵖ (R_9 prm)ᵐᵒᵖ = ArithmeticFunction.cardFactors prm.n := by
  exact_mod_cast (T_545 (P_5.symmetric (P_5_R_9 prm))).symm.trans (R_9_length_op_eq prm)

end DartLean
