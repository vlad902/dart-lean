module

public import DartLean.Slop.Products.EventuallyPeriodic
public import TauCeti.Algebra.Algebra.PeriodicSequences

@[expose] public section

/-! # Bridge between `PeriodicSeq` and TauCeti's periodic sequences -/

namespace DartLean

/-- Our `PeriodicSeq D` is the `ℤ`-subalgebra of periodic sequences from TauCeti, as a subring. -/
theorem PeriodicSeq_eq_tauCeti (D : Type*) [CommRing D] :
    PeriodicSeq D = (TauCeti.periodicSequences (R := ℤ) (S := D)).toSubring :=
  Subring.ext fun f ↦ by
    rw [mem_periodicSeq, Subalgebra.mem_toSubring, TauCeti.mem_periodicSequences_iff]

end DartLean
