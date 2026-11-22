module

public import DartLean.Slop.Annihilators.BaerCoHopfianSemiprimary
public import DartLean.RingProperties.P_20.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100828` — Baer ∧ orthogonally finite ∧ left co-Hopfian ⟹ semiprimary

**Proof.**  Elementary; no literature source is known.  Orthogonal finiteness splits
`1 = e₁ + ⋯ + eₙ` into primitive idempotents (`exists_splitsIntoPrimitives_one`).

1. *Baer step.*  For primitive `e` and `0 ≠ d ∈ eRe`, write `l(d) = R g` with `g² = g`.  Then
   `h = e (1 - g) e` is an idempotent of `eRe` with `h d = d`, so `h = e`, and every
   `z ∈ R e ∩ l(d)` is `z = z h = (z - z g) e = 0`.
2. *Co-Hopfian step.*  So `x = d + (1 - e)` has `l(x) = 0`, hence is a unit, and `d` is left
   invertible in `eRe` (`QuasiContinuousSemiperfect.exists_corner_leftInv_of_p83`).  Thus every
   `eᵢ` is a local idempotent (so `R` is semiperfect, Anderson–Fuller 27.6) and `eᵢ J eᵢ = 0` (a
   nonzero `eᵢ x eᵢ`, `x ∈ J`, would put `eᵢ` into `J`).
3. *Pigeonhole.*  In a product `x₁ ⋯ xₙ` of elements of `J`, insert `1 = ∑ eᵢ` before the first
   factor and after every factor; each word `e_{i₀} x₁ e_{i₁} ⋯ xₙ e_{iₙ}` has `n + 1` indices
   from `n` idempotents, so two coincide, and the segment between them lies in
   `e J e = 0`.  So `Jⁿ = 0` and `R` is semiprimary.

Only `l(d)` being a summand for single elements `d` is used from Baer (left Rickart), but under
orthogonal finiteness left Rickart and Baer coincide (`T_621`).  No Nontrivial hypothesis is
needed.
-/

variable {R : Type u} [Ring R]

/-- **T_100828** (DaRT side codes `0 ∧ 2 ∧ 0 ⟹ 0`): *Baer ∧ left co-Hopfian ∧ orthogonally finite
⟹ semiprimary*. -/
@[dart_ring_theorem]
theorem T_100828 : P_7 R ∧ P_83.left R ∧ P_39 R → P_20 R := fun ⟨h7, h83, h39⟩ =>
  BaerCoHopfian.isSemiprimaryRing h7 h39 h83

/-- The mirror of **T_100828**: *Baer ∧ right co-Hopfian ∧ orthogonally finite ⟹ semiprimary*. -/
theorem T_100828_right : P_7 R ∧ P_83.right R ∧ P_39 R → P_20 R := by
  rintro ⟨h7, h83, h39⟩
  have h7' : P_7 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_7).mp h7
  have h39' : P_39 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_39).mp h39
  exact (SymmetricRingProperty.symmetric_iff' R P_20).mpr (T_100828 (R := Rᵐᵒᵖ) ⟨h7', h83, h39'⟩)

end DartLean
