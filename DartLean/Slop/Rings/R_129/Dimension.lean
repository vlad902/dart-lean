module

public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Rings.R_129.Basic

@[expose] public section

namespace DartLean

universe u

/-! # `DIM_000001` for `RING_000129`: Krull dimension `1`

DaRT records `DIM_000001 = 1` on both sides for `RING_000129`, and that is right: the ring is a
discrete valuation ring (`DartLean/Slop/Rings/R_129/Basic.lean`), and a DVR has exactly the two
primes `0 ⊊ (x)`.

`DIM_000001` is DaRT's *classical* Krull dimension, `ringClassicalKrullDim`; since `R_129` is
commutative it agrees with Mathlib's `ringKrullDim`
(`ringClassicalKrullDim_eq_ringKrullDim`), and it is left/right symmetric
(`ringClassicalKrullDim_op`). -/

/-- **`ringKrullDim R_129 = 1`** — `R_129` is a discrete valuation ring. -/
@[dart_ring_fact]
theorem R_129_krullDim_eq (prm : R_129.Param.{u}) : ringClassicalKrullDim (R_129 prm) = 1 :=
  (ringClassicalKrullDim_eq_ringKrullDim _).trans (IsDiscreteValuationRing.ringKrullDim_eq_one (R_129 prm))

/-- **`DIM_000001` on the right for `RING_000129`**. -/
@[dart_ring_fact]
theorem R_129_krullDim_op_eq (prm : R_129.Param.{u}) :
    ringClassicalKrullDim (R_129 prm)ᵐᵒᵖ = 1 := by
  rw [ringClassicalKrullDim_op]
  exact R_129_krullDim_eq prm

/-- **`RING_000129` has cardinality `#k ^ ℵ₀`** (`DIM_000003`).  `R_129` is the subring of
`k⟦x⟧` of series with `[kᵖ(k₀, k₁, …) : kᵖ] < ∞`; it lies in `k⟦x⟧` and contains `kᵖ⟦x⟧`, and
`#kᵖ = #k` because Frobenius is injective. -/
@[dart_ring_fact]
theorem R_129_card_eq (prm : R_129.Param.{u}) :
    Cardinal.mk (R_129 prm) = Cardinal.mk prm.k ^ Cardinal.aleph0 := by
  have hk : Cardinal.mk prm.k ≤ Cardinal.mk ↥(R_129Pth prm) :=
    Cardinal.mk_le_of_injective (f := fun a : prm.k => (⟨frobenius prm.k prm.p a, a, rfl⟩ :
      ↥(R_129Pth prm))) fun a b h => frobenius_inj prm.k prm.p (congrArg Subtype.val h)
  change Cardinal.mk ↥(coeffFiniteSubring (K := R_129K prm) ↥(R_129Pth prm)) = _
  rw [CardFam.mk_coeffFiniteSubring hk, le_antisymm (Cardinal.mk_subtype_le _) hk]

end DartLean
