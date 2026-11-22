module

public import DartLean.Slop.Socle.SemiArtinianVRing
public import DartLean.Slop.RingProperties.P_16.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100439` — a right V-ring is fully semiprime

**Citation** (`T_100439/CITE.yaml`): G. O. Michler and O. E. Villamayor, *On rings whose simple
modules are injective*, J. Algebra 25 (1973), 185–201, Corollary 2.2, p. 187: *in a right V-ring every
right ideal is idempotent*; hence every two-sided ideal `I` has `I = I²`, so every ideal is
semiprime.

**Statement vs entry.**  The entry's row (right V ⟹ fully semiprime) is `T_100439`; its mirror
(left V ⟹ fully semiprime, added by DaRT since `symmetric: false`) is `T_100439_left`.  The Lean
proof does not go through idempotence of ideals: it uses the existing
`factorSemiprime_of_vRing` (`DartLean/Slop/Socle/SemiArtinianVRing.lean`): if `a R a ⊆ I` and `a ∉ I`,
Villamayor's criterion gives a maximal left ideal `𝔪 ⊇ I` with `a ∉ 𝔪`, so `1 = m + s a` and
`a = a m + a s a ∈ 𝔪`.  `FactorSemiprime` (every factor ring by a two-sided ideal is semiprime,
elementwise) then gives `P_16` via `semiprime_quotient_iff`. -/

variable {R : Type u} [Ring R]

/-- Every factor ring semiprime (elementwise, `FactorSemiprime`) ⟹ fully semiprime (`P_16`). -/
theorem P_16_of_factorSemiprime (h : FactorSemiprime R) : P_16 R := by
  intro I _
  rw [semiprime_quotient_iff]
  intro a ha
  have := h I.asIdeal inferInstance a fun r => by simpa using ha r
  simpa using this

/-- **Mirror of T_100439**: a left V-ring is fully semiprime. -/
theorem T_100439_left (hV : P_75.left R) : P_16 R :=
  P_16_of_factorSemiprime (factorSemiprime_of_vRing hV)

/-- **T_100439**: a right V-ring is fully semiprime. -/
@[dart_ring_theorem]
theorem T_100439 (hV : P_75.right R) : P_16 R :=
  P_16_of_factorSemiprime (FactorSemiprime.of_mulOpposite (factorSemiprime_of_vRing hV))

end DartLean
