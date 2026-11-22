module

public import DartLean.Slop.Endomorphism.EndFinsuppTranspose
public import DartLean.RingProperties.P_162.Def
public import DartLean.Slop.Rings.R_174.Def

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `RING_000174` is transpose-stable

`RCFM_ω(ℚ)` is cut out of the column-finite matrix ring by row-finiteness, and the transpose of a
row-finite (column-finite) matrix is again one, so transposition is an involutive
anti-automorphism of `R_174`. -/

theorem R_174Sub_rowFinite (f : Module.End ℚ (ℕ →₀ ℚ)) (hf : f ∈ R_174Sub) : RowFinite f := hf

theorem R_174Sub_transpose_mem (f : Module.End ℚ (ℕ →₀ ℚ)) (hf : f ∈ R_174Sub) :
    transpose f (R_174Sub_rowFinite f hf) ∈ R_174Sub :=
  rowFinite_transpose f _

/-- Transposition is an involutive anti-automorphism of `R_174`. -/
noncomputable instance : StarRing R_174 :=
  starRingOfTransposeStable R_174Sub R_174Sub_rowFinite R_174Sub_transpose_mem

/-- `RING_000174` is **anti-automorphic** (`PROP_000162`): the transpose. -/
@[dart_ring_property]
theorem P_162_R_174 : P_162 R_174 := ⟨starRingEquiv⟩

end DartLean
