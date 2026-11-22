module

public import DartLean.Slop.Rings.R_220.Def
public import Mathlib.SetTheory.Cardinal.Continuum
public import DartLean.Slop.Rings.R_220.Spectrum
public import DartLean.Slop.Rings.R_220.GlobalDim
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.GlobalDimNonReduced

@[expose] public section

namespace DartLean

/-- `RING_000220` has the cardinality of the continuum: its underlying set is `∏_{ℕ+} ℤ`. -/
@[dart_ring_fact]
theorem R_220_card_eq : Cardinal.mk R_220 = Cardinal.continuum := by
  change Cardinal.mk (ℕ+ → ℤ) = _
  rw [Cardinal.mk_arrow, Cardinal.mk_int, Cardinal.mk_pnat, Cardinal.lift_aleph0,
    Cardinal.aleph0_power_aleph0]

/-- `RING_000220` has **infinite Krull dimension** (DaRT records it as unknown). With a free
ultrafilter on the odd primes `q`, the primes `{x | ord₂ ψ_q(x) ≫ q^k}` (`UOrd.ordIdeal` for the
`2`-adic orders of the ghost coordinates) form an infinite strictly decreasing chain;
`ofPrimes (q ↦ 2^{q^{k+1}})` separates consecutive ones. -/
@[dart_ring_fact]
theorem R_220_krullDim_eq : ringClassicalKrullDim R_220 = ⊤ :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (UOrd.ringKrullDim_eq_top_of_ordChain R_220.twoAdicData (fun k q ↦ q.val ^ k)
    (fun _ q ↦ Nat.one_le_pow _ _ q.property.1.pos)
    (fun k q ↦ Nat.pow_le_pow_right q.property.1.pos (Nat.le_succ k))
    R_220.ordChain_sep)

/-- **`DIM_000005` for `RING_000220`: weak global dimension `∞`.** With `Jev`/`Iod` the elements
whose ghost coordinates vanish at odd/even indices and `Kev` those with even ghost coordinates:
`Iod ≅ R ⧸ Jev`, `Kev ≅ Iod × Jev`, `R ⧸ Kev` is Boolean, and `R ⧸ Iod ≅ R e₂ ⊆ Jev` with cokernel
killed by `Kev`. A least `f` with `fd Jev < f + 1` would give `fd Jev < f`
(`R_220.weakGlobalDim_eq_top`). -/
@[dart_ring_fact]
theorem R_220_weakGlobalDim_eq : weakGlobalDim R_220 = ⊤ := R_220.weakGlobalDim_eq_top

end DartLean
