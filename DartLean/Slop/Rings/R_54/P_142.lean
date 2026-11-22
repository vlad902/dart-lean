module

public import DartLean.Slop.Rings.R_54.RegularLocus

@[expose] public section

open TrivSqZeroExt

namespace DartLean

/-- **`RING_000054` is J-0** (`PROP_000142`): its regular locus is the basic open `D((2, 0))`
(`R_54.regularLocus_eq`), which contains the nil prime `0 ⋉ V`. -/
@[dart_ring_property]
theorem P_142_R_54 : P_142 R_54 := by
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  change ∃ U : Set (PrimeSpectrum (TrivSqZeroExt R_69 Zpinf)), IsOpen U ∧ U.Nonempty ∧
    U ⊆ regularLocus (TrivSqZeroExt R_69 Zpinf)
  rw [R_54.regularLocus_eq]
  exact ⟨_, (PrimeSpectrum.basicOpen _).isOpen, ⟨_, R_54.kerPrime_mem_basicOpen⟩,
    subset_rfl⟩

end DartLean
