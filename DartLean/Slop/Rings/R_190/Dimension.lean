module

public import DartLean.Slop.Rings.R_190.WeakGlobalDim
public import DartLean.Slop.Rings.R_190.Krull
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.CharZero.Infinite
public import DartLean.Slop.Dimension.GlobalDimNonReduced

@[expose] public section

namespace DartLean

variable {prm : R_190.Param}

/-- **DART's `DIM_000005` for `RING_000190`: `∞`.**  `R ⧸ l(a)` is a direct summand of its own
syzygy `l(a)` and is not flat. -/
@[dart_ring_fact]
theorem R_190_weakGlobalDim_eq (prm : R_190.Param) : weakGlobalDim (R_190 prm) = ⊤ :=
  GlobalDimNonReduced.weakGlobalDim_eq_top_of_retract (R_190.L prm) (R_190.ι prm)
    (R_190.φ prm) R_190.φ_ι (R_190.a_mem_L prm) R_190.a_mul_ne

section
/-- **Classical Krull dimension of `RING_000190`: `∞`.**  The ideals `I_K` (normal-form monomials
with a block entry `≤ K`) form an infinite strictly increasing chain of primes
(`R_190.isPrimeIdeal_I`, `R_190.I_lt_succ`). -/
@[dart_ring_fact]
theorem R_190_krullDim_eq (prm : R_190.Param) : ringClassicalKrullDim (R_190 prm) = ⊤ := by
  let f : ℕ → {P : TwoSidedIdeal (R_190 prm) // IsPrimeIdeal P} :=
    fun n => ⟨R_190.I prm n, R_190.isPrimeIdeal_I prm n⟩
  have hf : StrictMono f :=
    strictMono_nat_of_lt_succ fun n => Subtype.mk_lt_mk.mpr (R_190.I_lt_succ prm n)
  rw [ringClassicalKrullDim, Order.krullDim_eq_top_iff]
  exact ⟨fun n => ⟨LTSeries.mk n (fun i => f i) fun _ _ h => hf h, rfl⟩⟩
end

end DartLean
