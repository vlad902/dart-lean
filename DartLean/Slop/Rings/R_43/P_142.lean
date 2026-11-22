module

public import DartLean.Slop.Rings.R_43.P_141

@[expose] public section

open TrivSqZeroExt

namespace DartLean

/-- **`RING_000043` is not J-0** (`PROP_000142`): a non-nilpotent `f` has `f.fst ≠ 0` (the ideal
`0 ⋉ M` is nil), so `D(f)` contains a singular maximal ideal `pℤ ⋉ M`; hence the regular locus
`{0 ⋉ M}` contains no nonempty open set (`NilKernel.not_P_142_of_forall_not_isNilpotent`). -/
@[dart_ring_property]
theorem not_P_142_R_43 : ¬ P_142 R_43 :=
  NilKernel.not_P_142_of_forall_not_isNilpotent (TrivSqZeroExt ℤ R_43M) fun f hf =>
    have hf0 : f.fst ≠ 0 := fun h0 =>
      hf (mem_nilradical.mp (R_43_kerIdeal_le_nilradical (TrivInt.mem_kerIdeal_iff_fst.mpr h0)))
    let ⟨Q', hQ', hfQ'⟩ := R_43.exists_singular_avoiding hf0
    ⟨Q', hfQ', hQ'⟩

end DartLean
