module

public import DartLean.Slop.OreExtension.OrePolyInner
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

/-! # Helpers for the leftover subset cells

* `OrePoly.isUnit_iff_eq_C_of_inner`: the units of `k[t; σ, δ]` over a division ring with an
  **inner** `σ`-derivation are the nonzero constants (transport along `equivSkewOfInner` to the
  skew polynomial ring `k[s; σ]`, where degrees add). -/

universe u

namespace OrePoly

variable {k : Type u} [DivisionRing k] {σ : k →+* k} {δ : OreDerivation k σ} {c : k}

/-- **Units of `k[t; σ, δ]` with `δ` inner**: the nonzero constants. -/
theorem isUnit_iff_eq_C_of_inner (hδ : ∀ a, δ a = σ a * c - c * a) {f : OrePoly δ} :
    IsUnit f ↔ ∃ a : k, a ≠ 0 ∧ f = C δ a := by
  let _inst := σ.powersMulSemiringAction
  have hφ : (SkewPolynomial.φ : k →+* k) = σ := phi_powersMulSemiringAction σ
  constructor
  · intro hf
    obtain ⟨a, ha, h⟩ := SkewPolynomial.isUnit_iff_eq_C_of_divisionRing.mp (hf.map (toSkew hφ hδ))
    refine ⟨a, ha, ?_⟩
    have h2 := congrArg (ofSkew hφ hδ) h
    rw [← RingHom.comp_apply, ofSkew_comp_toSkew, RingHom.id_apply] at h2
    rw [h2, ← SkewPolynomial.CRingHom_eq_C, ofSkew_C]
  · rintro ⟨a, ha, rfl⟩
    exact (IsUnit.mk0 a ha).map (C δ)

end OrePoly

end DartLean
