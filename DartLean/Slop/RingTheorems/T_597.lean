module

public import DartLean.Slop.RingTheorems.T_596
public import DartLean.Slop.RingTheorems.T_100114
public import DartLean.Slop.RingTheorems.T_309
public import DartLean.Slop.RingTheorems.T_355

@[expose] public section

universe u

namespace DartLean

/-- DART `LOG_000597`: *"ring is regular `===>` ring is J-0."*

No citation (`citation: []`).  A regular ring is J-1 (`T_596`) and normal (`T_100114`), hence
reduced (`T_309`), and a reduced J-1 ring is J-0 (`T_355`).

**Extra hypothesis: `Nontrivial R`.**  The zero ring is (vacuously) regular, but not J-0, since its
spectrum is empty and so has no nonempty open subset. -/
@[dart_ring_theorem]
theorem T_597 {R : Type u} [Ring R] [Nontrivial R] : P_116 R → P_142 R := fun h =>
  T_355 ⟨T_596 h, T_309 (T_100114 h)⟩

end DartLean
