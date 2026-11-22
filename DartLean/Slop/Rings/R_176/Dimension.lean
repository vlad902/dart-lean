module

public import DartLean.Slop.Rings.R_176.Def
public import DartLean.Slop.Endomorphism.EndFinsuppCard
public import DartLean.Slop.Rings.R_176.Krull

@[expose] public section

namespace DartLean

/-- **`#R_176 = 𝔠`** (DART `DIM_000003`): `T_ω(ℚ)` sits in `End_ℚ(ℕ →₀ ℚ)` (of cardinality `𝔠`)
and contains all diagonal matrices. -/
@[dart_ring_fact]
theorem R_176_card_eq : Cardinal.mk R_176 = Cardinal.continuum := by
  refine EndFinsupp.mk_eq_continuum_of_diagMap R_176.toEnd R_176.toEnd_injective fun g => ?_
  refine ⟨⟨EndFinsupp.diagMap g, ?_⟩, rfl⟩
  intro i j hji
  rw [EndFinsupp.entry_diagMap]
  exact Finsupp.single_eq_of_ne' (by omega)

section
open R_176.Krull in
/-- **`T_ω(ℚ)` has infinite classical Krull dimension** (DART `DIM_000001`). -/
@[dart_ring_fact]
theorem R_176_krullDim_eq : ringClassicalKrullDim R_176 = ⊤ := by
  have h : R_176Sub = UTSub ℚ := Subalgebra.ext fun _ => Iff.rfl
  have e : R_176 ≃+* UT ℚ := (Subalgebra.equivOfEq _ _ h).toRingEquiv
  rw [ringClassicalKrullDim_eq_of_ringEquiv e]
  exact ringClassicalKrullDim_UT
end

end DartLean
