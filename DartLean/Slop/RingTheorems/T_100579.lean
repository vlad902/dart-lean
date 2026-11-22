module

public import DartLean.Slop.Valuation.FGCHelpers
public import DartLean.RingProperties.P_1.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100579` — a commutative serial self-injective ring is a maximal ring

**Citation** (`T_100579/CITE.yaml`): G. B. Klatt and L. S. Levy, *Pre-self-injective rings*,
Trans. AMS 137 (1969) 407–419, Theorem 2.3 (a self-injective valuation ring is maximal), applied
to each valuation-ring factor of a commutative serial ring.

**Proof** (`FGCHelpers.isLinearlyCompact_of_P_77_of_injective`).  Let `R = ⊕ Iᵢ` with uniserial
ideals `Iᵢ` and write `1 = ∑ aᵢ`, `aᵢ ∈ Iᵢ`.  Then `aᵢ aⱼ ∈ Iᵢ ∩ Iⱼ = 0` for `i ≠ j`, so the
`aᵢ` are complete orthogonal idempotents and `R ≅ ∏ R ⧸ (1 - aᵢ)`.  An ideal `J ⊇ (1 - aᵢ)` is
`(J ∩ Iᵢ) + (1 - aᵢ)`, so the ideals of `R ⧸ (1 - aᵢ)` form a chain: each factor is a valuation
ring.  Each factor is self-injective (a direct factor of a self-injective ring), hence maximal
(Klatt–Levy 2.3, `ValuationSelfInjective.congruenceSolvable_of_baer'`); and a finite product of
maximal rings is maximal.

Together with existing rules (commutative serial ⟹ Bézout, maximal ⟹ almost maximal) and T_100577
the ring is moreover FGC.  No converse: `ℤ_p` is a maximal valuation domain, serial, not
self-injective. -/

variable {R : Type u} [Ring R]

/-- **T_100579** (`0:1 ∧ 2:77 ∧ 2:80 ⟹ 0:171`): *commutative ∧ serial ∧ self-injective ⟹ maximal
ring.* -/
@[dart_ring_theorem]
theorem T_100579 : P_1 R ∧ P_77.left R ∧ P_80.left R → P_171 R := by
  rintro ⟨hcomm, h77, h80⟩
  have hc : IsMulCommutative R := hcomm
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc, (p170_left_iff_isLinearlyCompact R).mpr
    (FGCHelpers.isLinearlyCompact_of_P_77_of_injective h77 h80)⟩

/-- **T_100579, mirror** (`0:1 ∧ 3:77 ∧ 3:80 ⟹ 0:171`). -/
theorem T_100579_right : P_1 R ∧ P_77.right R ∧ P_80.right R → P_171 R := by
  rintro ⟨hcomm, h77, h80⟩
  have hc : IsMulCommutative R := hcomm
  exact T_100579 ⟨hcomm, (RingProperty.left_iff_right_of_isMulCommutative hc).mpr h77,
    (RingProperty.left_iff_right_of_isMulCommutative hc).mpr h80⟩

end DartLean
