module

public import DartLean.Slop.Rings.R_120.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

/-- Cohn's monoid has no nontrivial units: a product with nonempty `x`-part never collapses to
`1`, and `yⁿ yᵐ = 1` forces `n = m = 0`. -/
theorem M_120.isUnit_iff_eq_one (g : M_120) : IsUnit g ↔ g = 1 := by
  refine ⟨fun hg => ?_, fun h => h ▸ isUnit_one⟩
  obtain ⟨h, hgh⟩ := hg.exists_right_inv
  obtain ⟨l, n⟩ := g
  obtain ⟨l', m⟩ := h
  cases l' with
  | nil =>
    rw [M_120.mul_nil, M_120.one_def] at hgh
    simp only [M_120.mk.injEq, Nat.add_eq_zero_iff] at hgh
    rw [M_120.one_def, hgh.1, hgh.2.1]
  | cons j t =>
    rw [M_120.mul_cons, M_120.one_def] at hgh
    simp at hgh

/-- The units of `ℚ[M]` are the nonzero scalars. -/
theorem R_120_mem_units_iff (x : R_120) :
    x ∈ units R_120 ↔ ∃ c : ℚ, c ≠ 0 ∧ x = MonoidAlgebra.single (1 : M_120) c := by
  have : TwoUniqueProds M_120 := TwoUniqueProds.of_covariant_right
  refine (MonoidAlgebra.isUnit_iff_of_twoUniqueProds (D := ℚ) (G := M_120)
    (p := (x : MonoidAlgebra ℚ M_120))).trans ?_
  simp only [M_120.isUnit_iff_eq_one, isUnit_iff_ne_zero]
  constructor
  · rintro ⟨g, c, rfl, hc, h⟩
    exact ⟨c, hc, h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨1, c, rfl, hc, h⟩

/-- `SUBSET_000002`: the units of `R_120 = ℚ[M]` are the nonzero scalars, `ℚ ∖ {0}`. -/
@[dart_ring_fact]
theorem R_120_units_eq :
    units R_120 = {x | ∃ c : ℚ, c ≠ 0 ∧ x = MonoidAlgebra.single (1 : M_120) c} :=
  Set.ext R_120_mem_units_iff

end DartLean
