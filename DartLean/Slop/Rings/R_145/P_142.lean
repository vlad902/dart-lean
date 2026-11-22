module

public import DartLean.Slop.Rings.R_145.RegularLocus

@[expose] public section

open TrivSqZeroExt

namespace DartLean

variable {prm : R_145.Param}

/-- **`RING_000145` is J-0** (`PROP_000142`): its regular locus is the basic open
`D((x(1-x), 0))` (`R_145.regularLocus_eq`), which contains the nil prime `0 ⋉ Q/S_ℳ`. -/
@[dart_ring_property]
theorem P_142_R_145 (prm : R_145.Param) : P_142 (R_145 prm) := by
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  change ∃ U : Set (PrimeSpectrum (TrivSqZeroExt (R_144 prm) (Mod145 prm))), IsOpen U ∧ U.Nonempty ∧
    U ⊆ regularLocus (TrivSqZeroExt (R_144 prm) (Mod145 prm))
  rw [R_145.regularLocus_eq]
  exact ⟨_, (PrimeSpectrum.basicOpen _).isOpen, ⟨_, R_145.kerPrime_mem_basicOpen⟩,
    subset_rfl⟩

end DartLean
