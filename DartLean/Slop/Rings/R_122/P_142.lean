module

public import DartLean.Slop.Rings.R_122.RegularLocus

@[expose] public section

open TrivSqZeroExt

namespace DartLean

/-- **`RING_000122` is J-0** (`PROP_000142`): its regular locus is the basic open `D((2, 0))`
(`R_122.regularLocus_eq`), which contains the nil prime `0 ⋉ M`. -/
@[dart_ring_property]
theorem P_142_R_122 : P_142 R_122 := by
  refine ⟨inferInstance, ?_⟩
  change ∃ U : Set (PrimeSpectrum (TrivSqZeroExt ℤ_[2] Zpinf)), IsOpen U ∧ U.Nonempty ∧
    U ⊆ regularLocus (TrivSqZeroExt ℤ_[2] Zpinf)
  rw [R_122.regularLocus_eq]
  exact ⟨_, (PrimeSpectrum.basicOpen _).isOpen, ⟨_, R_122.kerPrime_mem_basicOpen⟩,
    subset_rfl⟩

end DartLean
