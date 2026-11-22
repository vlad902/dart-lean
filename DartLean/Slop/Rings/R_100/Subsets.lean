module

public import DartLean.Slop.Rings.R_100.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

universe u

/-- The units of Nagata's ring `ℚ[x]_S`, `S = ⋂ (ℚ[x] ∖ Pᵢ)`, are the fractions `a / s` whose
numerator avoids every `Pᵢ`. -/
theorem R_100_mem_units_iff (prm : R_100.Param) (x : R_100 prm) :
    x ∈ units (R_100 prm) ↔ ∃ (a : R_100Poly) (s : S_100 prm),
      IsLocalization.mk' (R_100 prm) a s = x ∧ ∀ i, a ∉ R_100P prm i := by
  have hsat : ∀ a b : R_100Poly, a * b ∈ S_100 prm → a ∈ S_100 prm := fun a b hab => by
    rw [S_100, mem_iUnionPrimeCompl] at hab ⊢
    exact fun i ha => hab i (Ideal.mul_mem_right b _ ha)
  refine (IsLocalization.isUnit_iff_exists_mk'_of_saturated hsat x).trans ?_
  simp only [S_100, mem_iUnionPrimeCompl]

/-- `units (R_100 prm)` as a set (`R_100_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_100_units_eq (prm : R_100.Param) :
    (units (R_100 prm) : Set (R_100 prm)) =
      {x : R_100 prm | ∃ (a : R_100Poly) (s : S_100 prm), IsLocalization.mk' (R_100 prm) a s = x ∧ ∀
        i, a ∉ R_100P prm i} :=
  Set.ext fun y => R_100_mem_units_iff (x := y)

end DartLean
