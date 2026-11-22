module

public import DartLean.Slop.Rings.R_194.Lemma22
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

universe u

/-- The units of Heitmann's `A_S`, `S = A ∖ ⋃ fᵢA`, are the fractions `a / s` whose numerator lies
in no `fᵢA`. -/
theorem R_194_mem_units_iff (prm : R_194.Param.{u}) (x : R_194 prm) :
    x ∈ units (R_194 prm) ↔ ∃ (a : R_194.A prm) (s : R_194.Sm prm),
      IsLocalization.mk' (Localization (R_194.Sm prm)) a s = x ∧ ∀ j, a ∉ R_194.P prm j := by
  have memSm : ∀ a : R_194.A prm, a ∈ R_194.Sm prm ↔ ∀ j, a ∉ R_194.P prm j := fun a =>
    ⟨fun h j => R_194.Sm_le_primeCompl prm j h, fun h => Submonoid.subset_closure fun hU => by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hU
      exact h j hj⟩
  have hsat : ∀ a b : R_194.A prm, a * b ∈ R_194.Sm prm → a ∈ R_194.Sm prm := fun a b hab => by
    rw [memSm] at hab ⊢
    exact fun j ha => hab j (Ideal.mul_mem_right b _ ha)
  refine (IsLocalization.isUnit_iff_exists_mk'_of_saturated (S := Localization (R_194.Sm prm))
    hsat x).trans ?_
  simp only [memSm]

/-- `units (R_194 prm)` as a set (`R_194_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_194_units_eq (prm : R_194.Param.{u}) :
    (units (R_194 prm) : Set (R_194 prm)) =
      {x : R_194 prm | ∃ (a : R_194.A prm) (s : R_194.Sm prm), IsLocalization.mk'
        (Localization (R_194.Sm prm)) a s = x ∧ ∀ j, a ∉ R_194.P prm j} :=
  Set.ext fun y => R_194_mem_units_iff (x := y)

end DartLean
