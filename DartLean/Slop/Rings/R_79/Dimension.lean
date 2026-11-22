module

public import DartLean.Slop.Rings.R_79.Def
public import DartLean.Slop.ChainConditions.CompositionLengthOp
public import DartLean.Slop.Rings.R_79.GlobalDim
public import DartLean.Slop.Rings.R_79.Krull

@[expose] public section

namespace DartLean

open R_15.Split

/-- **DART's `DIM_000004` (left) for `RING_000079`: `2`.**  Upper bound: the Bergman–Dicks
sequence `0 → R ⊗_ℤ M⁶ → R ⊗_ℤ M → M → 0` (`R_79.GlDim.globalDimension_le_two`); lower bound:
`R_79` is left coherent but not left semihereditary, so already `w.gl.dim ≥ 2`. -/
@[dart_ring_fact]
theorem R_79_globalDimension_eq : globalDimension.{0} R_79 = 2 :=
  le_antisymm R_79.GlDim.globalDimension_le_two
    (R_79.GlDim.two_le_weakGlobalDim.trans (weakGlobalDim_le_globalDimension R_79))

/-- **DART's `DIM_000004` (right) for `RING_000079`: `2`** (transpose involution
`R_79 ≃ R_79ᵐᵒᵖ`, `P_163_R_79`). -/
@[dart_ring_fact]
theorem R_79_globalDimension_op_eq : globalDimension.{0} R_79ᵐᵒᵖ = 2 := by
  obtain ⟨_⟩ := P_163_R_79
  rw [← globalDimension_eq_of_ringEquiv (starRingEquiv (R := R_79)), R_79_globalDimension_eq]

/-- **DART's `DIM_000005` for `RING_000079`: `2`.** -/
@[dart_ring_fact]
theorem R_79_weakGlobalDim_eq : weakGlobalDim R_79 = 2 :=
  le_antisymm ((weakGlobalDim_le_globalDimension R_79).trans R_79.GlDim.globalDimension_le_two)
    R_79.GlDim.two_le_weakGlobalDim

section
open R_79.Krull in
/-- **DART's `DIM_000001` for `RING_000079`: `∞`.**  The kernels of the representations
`R_79 → End_{ℤ[X]}(ℤ[X]^{(ℕ)})` with `d_k = (1, 0, …, 0, X_k, …)` form an infinite strictly
increasing chain of prime ideals. -/
@[dart_ring_fact]
theorem R_79_krullDim_eq : ringClassicalKrullDim R_79 = ⊤ := by
  rw [ringClassicalKrullDim, Order.krullDim_eq_top_iff]
  exact ⟨fun n => ⟨⟨n, fun i => P i, fun i => P_strictMono (by
    simp only [Fin.val_castSucc, Fin.val_succ]; omega)⟩, rfl⟩⟩
end

end DartLean
