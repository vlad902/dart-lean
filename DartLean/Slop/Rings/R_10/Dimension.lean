module

public import DartLean.Slop.Rings.R_10.Def
public import DartLean.Slop.ChainConditions.ZModLength
public import DartLean.Slop.Rings.R_10.Subsets
public import DartLean.Slop.Socle.LoewyJacobsonPower
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Socle.LoewyLength

@[expose] public section

namespace DartLean

/-- **DART's recorded cardinality `pᵏ` for `RING_000010`.** -/
@[dart_ring_fact]
theorem R_10_card_eq (prm : R_10.Param) : Cardinal.mk (R_10 prm) = prm.p ^ prm.k := by
  rw [show (R_10 prm : Type) = ZMod (prm.p ^ prm.k) from rfl, Cardinal.mk_fintype, ZMod.card,
    Nat.cast_pow]

/-- **DART's recorded (left) composition length `k` for `RING_000010`.** -/
@[dart_ring_fact]
theorem R_10_length_eq (prm : R_10.Param) :
    Module.length (R_10 prm) (R_10 prm) = prm.k :=
  length_zmod_pow_eq prm.p prm.k prm.prime

/-- **DART's recorded right composition length `k` for `RING_000010`**: `R_10` is commutative,
so this transports from the left. -/
@[dart_ring_fact]
theorem R_10_length_op_eq (prm : R_10.Param) :
    Module.length (R_10 prm)ᵐᵒᵖ (R_10 prm)ᵐᵒᵖ = prm.k := by
  rw [length_op_eq_length, R_10_length_eq]

/-- DART's `DIM_000001` (Krull dimension) for `RING_000010`: `0`. `R_10` is finite, hence
Artinian, and an Artinian commutative ring has every prime ideal maximal
(`IsArtinianRing.isMaximal_of_isPrime`). -/
@[dart_ring_fact]
theorem R_10_krullDim_eq (prm : R_10.Param) : ringClassicalKrullDim (R_10 prm) = 0 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  have : NeZero (prm.p ^ prm.k) := ⟨pow_ne_zero prm.k prm.prime.pos.ne'⟩
  have hfin : Finite (R_10 prm) := inferInstanceAs (Finite (ZMod (prm.p ^ prm.k)))
  have hart : IsArtinianRing (R_10 prm) := isArtinian_of_finite
  have hdim : Ring.KrullDimLE 0 (R_10 prm) :=
    Ring.krullDimLE_zero_iff.mpr fun I _ => IsArtinianRing.isMaximal_of_isPrime I
  exact ringKrullDimZero_iff_ringKrullDim_eq_zero.mp hdim

/-- **DART's `DIM_000007` for `RING_000010`**: Loewy length `k`. `R_10` is finite with
`J = (p)`, so `J ^ j = (p ^ j)`, which vanishes exactly when `k ≤ j`. -/
@[dart_ring_fact]
theorem R_10_loewyLength_eq (prm : R_10.Param) :
    loewyLengthLeft (R_10 prm) = (prm.k : WithTop Ordinal.{0}) := by
  have := R_10_finite prm
  have hk : prm.k = (prm.k - 1) + 1 := by have := prm.one_lt_k; omega
  have hpow : ∀ j : ℕ, Ring.jacobson (R_10 prm) ^ j = Ideal.span {((prm.p ^ j : ℕ) : R_10 prm)} := by
    intro j
    rw [R_10_jacobson_eq, Ideal.span_singleton_pow, Nat.cast_pow]
  have key := loewyLengthLeft_eq_succ_of_finite (R := R_10 prm) (n := prm.k - 1) ?_ ?_
  · rw [← hk] at key; exact key
  · rw [← hk, hpow, Ideal.span_singleton_eq_bot]
    change ((prm.p ^ prm.k : ℕ) : ZMod (prm.p ^ prm.k)) = 0
    exact ZMod.natCast_self _
  · rw [hpow, Ne, Ideal.span_singleton_eq_bot]
    change ¬ ((prm.p ^ (prm.k - 1) : ℕ) : ZMod (prm.p ^ prm.k)) = 0
    rw [ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (pow_pos prm.prime.pos _) h
    have := (Nat.pow_le_pow_iff_right prm.prime.one_lt).1 this
    omega

/-- The right Loewy length of the commutative ring `R_10` is the left one (`R_10_loewyLength_eq`).
-/
@[dart_ring_fact]
theorem R_10_loewyLength_op_eq (prm : R_10.Param) :
    loewyLengthLeft (R_10 prm)ᵐᵒᵖ = (prm.k : WithTop Ordinal.{0}) :=
  (loewyLengthLeft_ringEquiv (RingEquiv.toOpposite (R_10 prm))).symm.trans (R_10_loewyLength_eq prm)

end DartLean
