module

public import DartLean.Slop.Rings.R_210.Dimension
public import DartLean.Slop.Rings.R_211.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.Polynomial.Cardinal

@[expose] public section

open Cardinal

namespace DartLean

/-- **`RING_000211` has cardinality `max ℵ₀ #K`** (`DIM_000003`): `#R[t] = max #R ℵ₀` and
`#R_210 = max ℵ₀ #K` (`R_210_card_eq`). -/
@[dart_ring_fact]
theorem R_211_card_eq (prm : R_211.Param.{u}) : Cardinal.mk (R_211 prm) = max ℵ₀ (#prm.K) := by
  change #(Polynomial (R_210 prm)) = _
  rw [Polynomial.cardinalMk_eq_max, R_210_card_eq, max_comm, ← max_assoc, max_self]

/-- **`ringKrullDim R_211 = ⊤`** (`DIM_000001`): `R_210[t]` maps onto `R_210` (`t ↦ 0`), which
has infinite Krull dimension (`R_210_krullDim_eq`). -/
@[dart_ring_fact]
theorem R_211_krullDim_eq (prm : R_211.Param.{u}) : ringClassicalKrullDim (R_211 prm) = ⊤ := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine top_le_iff.mp ?_
  rw [← ((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans (R_210_krullDim_eq prm))]
  change ringKrullDim (R_210 prm) ≤ ringKrullDim (Polynomial (R_210 prm))
  exact ringKrullDim_le_of_surjective (Polynomial.constantCoeff (R := R_210 prm))
    fun a => ⟨Polynomial.C a, Polynomial.coeff_C_zero⟩

/-- **`DIM_000005` for `RING_000211`: weak global dimension `∞`.**  The colon triple
`(U, Z, V)` of `R_210` (`Roitman.exists_colonTriple_atomicClosure`) passes coefficientwise to
`R_210[t]` (`ColonLoop.ColonTriple.polynomial`). -/
@[dart_ring_fact]
theorem R_211_weakGlobalDim_eq (prm : R_211.Param.{u}) : weakGlobalDim (R_211 prm) = ⊤ :=
  Roitman.weakGlobalDim_polynomial_atomicClosure_eq_top (R_210.T prm) (R_210.Zelt_ne_zero prm)
    (R_210.Zelt_not_isUnit prm)

/-- **`DIM_000004` (left) for `RING_000211`: global dimension `∞`** (`wgd ≤ gl.dim`). -/
@[dart_ring_fact]
theorem R_211_globalDimension_eq (prm : R_211.Param.{u}) :
    globalDimension.{u} (R_211 prm) = ⊤ :=
  GlobalDimNonReduced.globalDimension_eq_top_of_weakGlobalDim_eq_top (R_211_weakGlobalDim_eq prm)

/-- **`DIM_000004` (right) for `RING_000211`**: `R_211` is commutative. -/
@[dart_ring_fact]
theorem R_211_globalDimension_op_eq (prm : R_211.Param.{u}) :
    globalDimension.{u} (R_211 prm)ᵐᵒᵖ = ⊤ := by
  rw [← globalDimension_eq_of_ringEquiv (RingEquiv.toOpposite (R_211 prm))]
  exact R_211_globalDimension_eq prm

end DartLean
