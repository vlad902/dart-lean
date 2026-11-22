module

public import DartLean.Slop.Rings.R_144.DimOne
public import DartLean.Slop.Excellence.DimensionLEOneLocalJ0

@[expose] public section

namespace DartLean

variable {prm : R_144.Param}

/-- The regular locus of `R_144` is the generic point, i.e. the basic open set `D(x(1−x))`:
`(0)` is regular (`R_(0)` is the fraction field), and every nonzero prime contains `z = x(1−x)`
and is singular, since every element of `R_144` is a square (`𝔪 = 𝔪²` locally, so `R_𝔪` is not
Noetherian). -/
theorem R_144_regularLocus_eq :
    regularLocus (R_144 prm) = (PrimeSpectrum.basicOpen (z144 prm) : Set (PrimeSpectrum
        (R_144 prm))) := by
  ext p
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  by_cases hp : p.asIdeal = ⊥
  · have hreg : p ∈ regularLocus (R_144 prm) := by
      rcases p with ⟨I, hI⟩
      dsimp only at hp
      subst hp
      exact isRegularLocalRing_atPrime_bot (R_144 prm)
    refine ⟨fun _ => ?_, fun _ => hreg⟩
    rw [hp, Ideal.mem_bot]
    exact z144_ne_zero
  · refine ⟨fun h => absurd h (SqDomain.notMem_regularLocus p hp
      (SqDomain.forall_mem_sq_of_forall_sq R_144_exists_mul_self p.asIdeal)), fun h => ?_⟩
    exact absurd (z144_mem_of_isPrime p.isPrime hp) h

end DartLean
