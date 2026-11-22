module

public import DartLean.Slop.Rings.R_120.Def
public import DartLean.Slop.Framework.UnitsConstructions

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_120_zeroDivisors_eq : zeroDivisors R_120 = {0} := by
  dsimp [zeroDivisors]
  ext r
  simp [mem_nonZeroDivisors_iff_ne_zero]

@[dart_ring_fact]
theorem R_120_nilpotents_eq : nilpotents R_120 = {0} := by
  dsimp [nilpotents]
  ext r
  simp [isNilpotent_iff_eq_zero]

@[dart_ring_fact]
theorem R_120_idempotents_eq : idempotents R_120 = {0, 1} := by
  dsimp [idempotents]
  ext r
  simp only [IsIdempotentElem, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h2 : r * (r - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
    rcases mul_eq_zero.mp h2 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro (rfl | rfl) <;> simp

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
