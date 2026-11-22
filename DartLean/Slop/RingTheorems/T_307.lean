module

public import DartLean.RingProperties.P_123.Def
public import DartLean.Slop.RingProperties.P_126.Def
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000307`: *"ring is GCD domain `===>` ring is Schreier domain."*

Both `P_123` and `P_126` are `SymmetricRingProperty`s built with `ofCommRingProperty`, so no
sidedness is involved.

**Proof.** A Schreier domain (`P_126`) is an integrally closed domain (`P_127`) in which every
element is primal. Both halves are classical for a GCD domain:

* integrally closed: Mathlib's `GCDMonoid.toIsIntegrallyClosed`;
* primal: this is exactly Mathlib's `exists_dvd_and_dvd_of_dvd_mul`, the GCD-monoid statement
  that `k ∣ m * n` implies `k = d₁ * d₂` with `d₁ ∣ m` and `d₂ ∣ n` (the usual proof takes
  `d₁ = gcd k m`). -/
@[dart_ring_theorem]
theorem T_307 : P_123 R → P_126 R := by
  dsimp [P_123, P_126, P_127]
  rintro ⟨hcomm, hdom, hgcd⟩
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, ⟨hcomm, hdom, GCDMonoid.toIsIntegrallyClosed⟩, ?_⟩
  obtain ⟨inst⟩ := hgcd
  let := inst
  intro a b c hdvd
  obtain ⟨d₁, d₂, h₁, h₂, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  exact ⟨d₁, d₂, rfl, h₁, h₂⟩

end DartLean
