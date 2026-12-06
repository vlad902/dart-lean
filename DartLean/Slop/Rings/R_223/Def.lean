module

public import DartLean.Slop.Rings.R_222.Def
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

namespace DartLean

/-! # `RING_000223` — `R_222⟦X⟧`

DART: *the power series ring of `R_222`.*  Mathlib's `PowerSeries` is defined over any semiring,
with the non-commutative multiplication `(f g)ₙ = ∑_{i+j=n} fᵢ gⱼ` (`X` central). -/

/-- `RING_000223`: power series over `R_222`. -/
@[implicit_reducible]
noncomputable def R_223 := PowerSeries R_222


noncomputable instance : Ring R_223 := inferInstanceAs (Ring (PowerSeries R_222))

instance : Nontrivial R_223 := inferInstanceAs (Nontrivial (PowerSeries R_222))

attribute [dart_ring] R_223

end DartLean
