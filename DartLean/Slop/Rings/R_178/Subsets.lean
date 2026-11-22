module

public import DartLean.Slop.Rings.R_178.Def
public import DartLean.Slop.Framework.UnitsConstructions
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Rings.R_178.Properties
public import DartLean.Slop.Radicals.FiniteRingData

@[expose] public section

namespace DartLean

/-- **Nilpotents** of the 2-truncated Witt vectors `W₂(𝔽₂((t))^alg)`: the Witt vectors with
vanishing `0`th coefficient (the maximal ideal, which squares to zero). -/
theorem R_178_mem_nilpotents_iff (x : R_178) :
    x ∈ nilpotents R_178 ↔ (x : TruncatedWittVector 2 2 F₂tbar).coeff 0 = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    by_contra h
    have hu : IsUnit x := R_178_isUnit_of_coeff_zero_ne_zero x h
    have hnt : Nontrivial R_178 := R_178_nontrivial
    exact not_isUnit_zero (hn ▸ hu.pow n : IsUnit (0 : R_178))
  · intro h
    exact ⟨2, by rw [pow_two]; exact R_178_mul_eq_zero x x h h⟩

/-- `nilpotents R_178` as a set (`R_178_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_178_nilpotents_eq :
    (nilpotents R_178 : Set R_178) =
      {x : R_178 | (x : TruncatedWittVector 2 2 F₂tbar).coeff 0 = 0} :=
  Set.ext fun y => R_178_mem_nilpotents_iff (x := y)

/-- `R_178` is left Artinian, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_178_zeroDivisors_eq : zeroDivisors R_178 = (units R_178)ᶜ := by
  have : IsArtinianRing R_178 := P_63_left_R_178
  exact zeroDivisors_eq_compl_units_of_artinian

/-- **The prime radical** (`SUBSET_000011`): the nilpotent elements. -/
theorem R_178_mem_primeRadical_iff (x : R_178) :
    x ∈ primeRadical R_178 ↔ (x : TruncatedWittVector 2 2 F₂tbar).coeff 0 = 0 := by
  rw [← SetLike.mem_coe, primeRadical_eq_nilpotents_of_commRing]
  exact R_178_mem_nilpotents_iff x

/-- `primeRadical R_178` as a set (`R_178_mem_primeRadical_iff`). -/
@[dart_ring_fact]
theorem R_178_primeRadical_eq :
    (primeRadical R_178 : Set R_178) =
      {x : R_178 | (x : TruncatedWittVector 2 2 F₂tbar).coeff 0 = 0} :=
  Set.ext fun y => R_178_mem_primeRadical_iff (x := y)

local instance : IsLocalRing R_178 := R_178_isLocalRing

/-- **The Jacobson radical** of `W₂(𝔽₂((t))^alg)`: the (nilpotent) maximal ideal. -/
theorem R_178_mem_jacobson_iff (x : R_178) :
    x ∈ Ring.jacobson R_178 ↔ (x : TruncatedWittVector 2 2 F₂tbar).coeff 0 = 0 := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    by_contra h0
    exact h (R_178_isUnit_of_coeff_zero_ne_zero x h0)
  · intro h hu
    have hnt : Nontrivial R_178 := R_178_nontrivial
    obtain ⟨n, hn⟩ := (R_178_mem_nilpotents_iff x).mpr h
    exact not_isUnit_zero (hn ▸ hu.pow n : IsUnit (0 : R_178))

/-- `Ring.jacobson R_178` as a set (`R_178_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_178_jacobson_eq :
    (Ring.jacobson R_178 : Set R_178) =
      {x : R_178 | (x : TruncatedWittVector 2 2 F₂tbar).coeff 0 = 0} :=
  Set.ext fun y => R_178_mem_jacobson_iff (x := y)

/-- The maximal ideal of `W₂(𝔽₂((t))^alg)`. -/
theorem R_178_mem_maximalIdeal_iff (x : R_178) :
      x ∈ IsLocalRing.maximalIdeal R_178 ↔ (x : TruncatedWittVector 2 2 F₂tbar).coeff 0 = 0 := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact R_178_mem_jacobson_iff x

/-- `IsLocalRing.maximalIdeal R_178` as a set (`R_178_mem_maximalIdeal_iff`). -/
@[dart_ring_fact]
theorem R_178_maximalIdeal_eq :
    (IsLocalRing.maximalIdeal R_178 : Set R_178) =
      {x : R_178 | (x : TruncatedWittVector 2 2 F₂tbar).coeff 0 = 0} :=
  Set.ext fun y => R_178_mem_maximalIdeal_iff (x := y)

theorem R_178_mem_units_iff (x : R_178) :
    x ∈ units R_178 ↔ (x : TruncatedWittVector 2 2 F₂tbar).coeff 0 ≠ 0 := by
  rw [mem_units_iff_notMem_jacobson_of_isLocalRing, R_178_mem_jacobson_iff]

/-- `units R_178` as a set (`R_178_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_178_units_eq :
    (units R_178 : Set R_178) = {x : R_178 | (x : TruncatedWittVector 2 2 F₂tbar).coeff 0 ≠ 0} :=
  Set.ext fun y => R_178_mem_units_iff (x := y)

end DartLean
