module

public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Rings.R_51.Structure
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Annihilators.CommAlgebraSubsets
public import DartLean.Slop.Socle.SubsetsOpposite
public import DartLean.Slop.Socle.MinIdealSocle

@[expose] public section

open NNReal AddMonoidAlgebra IsLocalRing

namespace DartLean

/-- DART records the idempotents of `RING_000051` as `{0, 1}` (`SUBSET_000004`). Immediate from
locality: in a local ring one of `e`, `1 - e` is a unit, and an idempotent unit is `1`. -/
@[dart_ring_fact]
theorem R_51_idempotents_eq : idempotents R_51 = {0, 1} := by
  ext e
  constructor
  · intro he
    rcases IsIdempotentElem.eq_zero_or_eq_one_of_isLocalRing he with h | h <;> simp [h]
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

/-- The maximal ideal of `RING_000051`: the classes of the elements of `𝔽₂[ℝ≥0]` with vanishing
constant coefficient (those whose exponents are all positive). -/
theorem R_51_mem_maximalIdeal_iff (z : R_51) :
    z ∈ maximalIdeal R_51 ↔ ∃ g, π_51 g = z ∧ g.coeff 0 = 0 := by
  constructor
  · intro hz
    obtain ⟨g, rfl⟩ := π_51_surjective z
    refine ⟨g, rfl, ?_⟩
    by_contra h
    have hg1 : g.coeff 0 = 1 := by
      have h2 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
      exact h2 _ h
    have h1 : (g - 1).coeff 0 = 0 := by
      rw [coeff_sub]
      simp [hg1, one_def, coeff_single]
    have hn : IsNilpotent (π_51 g - 1) := by
      have := R_51_isNilpotent_of_coeff_zero (g - 1) h1
      rwa [map_sub, map_one] at this
    have hu : IsUnit (π_51 g) := by
      simpa using hn.isUnit_add_left_of_commute isUnit_one (Commute.all _ _)
    exact (mem_maximalIdeal _ |>.mp hz) hu
  · rintro ⟨g, rfl, h⟩
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨k, hk⟩ := R_51_isNilpotent_of_coeff_zero g h
    exact not_isUnit_zero (hk ▸ hu.pow k)

/-- `maximalIdeal R_51` as a set (`R_51_mem_maximalIdeal_iff`). -/
@[dart_ring_fact]
theorem R_51_maximalIdeal_eq :
    (maximalIdeal R_51 : Set R_51) = {z : R_51 | ∃ g, π_51 g = z ∧ g.coeff 0 = 0} :=
  Set.ext fun y => R_51_mem_maximalIdeal_iff (z := y)

/-- **Nilpotents** of `RING_000051`: the maximal ideal, i.e. the classes of the elements of
`𝔽₂[ℝ≥0]` with vanishing constant coefficient. -/
theorem R_51_mem_nilpotents_iff (z : R_51) :
    z ∈ nilpotents R_51 ↔ ∃ g, π_51 g = z ∧ g.coeff 0 = 0 := by
  have h := nilpotents_eq_maximalIdeal_of_isUnit_or_isNilpotent R_51_isUnit_or_isNilpotent
  rw [h, SetLike.mem_coe]
  exact R_51_mem_maximalIdeal_iff z

/-- `nilpotents R_51` as a set (`R_51_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_51_nilpotents_eq :
    (nilpotents R_51 : Set R_51) = {z : R_51 | ∃ g, π_51 g = z ∧ g.coeff 0 = 0} :=
  Set.ext fun y => R_51_mem_nilpotents_iff (z := y)

/-- **The prime radical** (`SUBSET_000011`): the nilpotent elements. -/
theorem R_51_mem_primeRadical_iff (z : R_51) :
    z ∈ primeRadical R_51 ↔ ∃ g, π_51 g = z ∧ g.coeff 0 = 0 := by
  rw [← SetLike.mem_coe, primeRadical_eq_nilpotents_of_commRing]
  exact R_51_mem_nilpotents_iff z

/-- `primeRadical R_51` as a set (`R_51_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_51_primeRadical_eq :
    (primeRadical R_51 : Set R_51) = {z : R_51 | ∃ g, π_51 g = z ∧ g.coeff 0 = 0} :=
  Set.ext fun y => R_51_mem_primeRadical_iff (z := y)

/-- **The Jacobson radical** of the local ring `RING_000051` is its maximal ideal. -/
theorem R_51_mem_jacobson_iff (z : R_51) :
    z ∈ Ring.jacobson R_51 ↔ ∃ g, π_51 g = z ∧ g.coeff 0 = 0 := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact R_51_mem_maximalIdeal_iff z

/-- `Ring.jacobson R_51` as a set (`R_51_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_51_jacobson_eq :
    (Ring.jacobson R_51 : Set R_51) = {z : R_51 | ∃ g, π_51 g = z ∧ g.coeff 0 = 0} :=
  Set.ext fun y => R_51_mem_jacobson_iff (z := y)

theorem R_51_mem_units_iff (z : R_51) :
    z ∈ units R_51 ↔ ¬ ∃ g, π_51 g = z ∧ g.coeff 0 = 0 := by
  rw [mem_units_iff_notMem_jacobson_of_isLocalRing, R_51_mem_jacobson_iff]

/-- `units R_51` as a set (`R_51_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_51_units_eq :
    (units R_51 : Set R_51) = {z : R_51 | ¬ ∃ g, π_51 g = z ∧ g.coeff 0 = 0} :=
  Set.ext fun y => R_51_mem_units_iff (z := y)

/-- **The socle** of `RING_000051` is `(X¹)`, the least nonzero ideal. -/
@[dart_ring_fact]
theorem R_51_socle_eq : Ring.socle R_51 = Ideal.span {x51 1} :=
  DartLean.socle_eq_of_isLeast _ span_x51_one_ne_bot span_x51_one_isLeast

/-- The right socle of the commutative ring `R_51`, read off the left one (`R_51_socle_eq`). -/
@[dart_ring_fact]
theorem R_51_socle_op_eq :
    (Ring.socle R_51ᵐᵒᵖ : Set R_51ᵐᵒᵖ) = MulOpposite.op '' (Ideal.span {x51 1} : Set R_51) :=
  coe_socle_op_eq _ (congrArg SetLike.coe (R_51_socle_eq))

/-- `R_51` is uniform: every nonzero ideal contains `X¹ ≠ 0`. -/
theorem R_51_uniform (I J : Ideal R_51) (hI : I ≠ ⊥) (hJ : J ≠ ⊥) : I ⊓ J ≠ ⊥ := by
  intro hbot
  have hmem : x51 1 ∈ I ⊓ J := ⟨x51_one_mem_of_ne_bot hI, x51_one_mem_of_ne_bot hJ⟩
  rw [hbot] at hmem
  exact x51_one_ne_zero ((Submodule.mem_bot _).mp hmem)

/-- **Zero divisors** of `RING_000051`: the (nil) maximal ideal. -/
theorem R_51_mem_zeroDivisors_iff (z : R_51) :
    z ∈ zeroDivisors R_51 ↔ ∃ g, π_51 g = z ∧ g.coeff 0 = 0 := by
  rw [mem_zeroDivisors_iff_mem_maximalIdeal_of_nil, R_51_mem_maximalIdeal_iff]
  intro x hx
  obtain ⟨g, rfl, hg⟩ := (R_51_mem_maximalIdeal_iff x).mp hx
  exact R_51_isNilpotent_of_coeff_zero g hg

/-- `zeroDivisors R_51` as a set (`R_51_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_51_zeroDivisors_eq :
    (zeroDivisors R_51 : Set R_51) = {z : R_51 | ∃ g, π_51 g = z ∧ g.coeff 0 = 0} :=
  Set.ext fun y => R_51_mem_zeroDivisors_iff (z := y)

/-- **The singular ideal** of `RING_000051` is the maximal ideal (`R_51` is uniform). -/
theorem R_51_mem_singularIdeal_iff (z : R_51) :
    z ∈ singularIdeal R_51 ↔ ∃ g, π_51 g = z ∧ g.coeff 0 = 0 := by
  rw [mem_singularIdeal_iff_mem_zeroDivisors_of_uniform R_51_uniform, R_51_mem_zeroDivisors_iff]

/-- `singularIdeal R_51` as a set (`R_51_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_51_singularIdeal_eq :
    (singularIdeal R_51 : Set R_51) = {z : R_51 | ∃ g, π_51 g = z ∧ g.coeff 0 = 0} :=
  Set.ext fun y => R_51_mem_singularIdeal_iff (z := y)

/-- The right singular ideal of the commutative ring `R_51`, read off the left one
(`R_51_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_51_singularIdeal_op_eq :
    (singularIdeal R_51ᵐᵒᵖ : Set R_51ᵐᵒᵖ) = MulOpposite.op ''
      {z : R_51 | ∃ g, π_51 g = z ∧ g.coeff 0 = 0} :=
  coe_singularIdeal_op_eq _ (R_51_singularIdeal_eq)

end DartLean
