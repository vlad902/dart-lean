module

public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_16.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100058` — a von Neumann regular ring is fully semiprime

DaRT only has the commutative version (`LOG_000173`: commutative ∧ fully semiprime ⟺
commutative ∧ von Neumann regular).  The implication vNr ⟹ fully semiprime needs no
commutativity: Lam, *A First Course in Noncommutative Rings* (DaRT's `PUB_000002`), Ex. 10.19.

Proof: if `a R a ⊆ I` then, writing `a = a y a`, `a ∈ a R a ⊆ I`.
-/

variable {R : Type u} [Ring R]

/-- A von Neumann regular ring is fully semiprime: every proper two-sided ideal is semiprime. -/
@[dart_ring_theorem]
theorem T_100058 : P_14 R → P_16 R := by
  intro hvnr I _
  refine (semiprime_quotient_iff I).mpr fun a ha => ?_
  obtain ⟨y, hy⟩ := hvnr a
  have h := ha y
  rwa [← hy] at h

end DartLean
