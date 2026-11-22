module

public import DartLean.Slop.Rings.R_94.Def
public import DartLean.Slop.Radicals.RadicalShape
public import DartLean.Slop.Products.PiNilpotencyIndex
public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.Annihilators.CommAlgebraSubsets
public import Mathlib.Analysis.Normed.Field.Lemmas
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

open MvPolynomial

namespace DartLean

/-- The maximal ideal of `R_94`. -/
@[dart_ring_fact]
theorem R_94_maximalIdeal_eq : IsLocalRing.maximalIdeal R_94 = Ideal.map π_94 (idealOfVars ℕ ℚ) := by
  refine le_antisymm ?_ ?_
  · intro z hz
    obtain ⟨f, rfl⟩ := π_94_surjective z
    have hc : constantCoeff f = 0 := by
      by_contra hne
      exact ((IsLocalRing.mem_maximalIdeal _).mp hz) (isUnit_of_φ_94_ne_zero (by simpa using hne))
    refine Ideal.mem_map_of_mem _ ?_
    rw [← pow_one (idealOfVars ℕ ℚ), mem_pow_idealOfVars_iff]
    intro x hx
    rcases Nat.eq_zero_or_pos (Finsupp.degree x) with h | h
    · rw [Finsupp.degree_eq_zero_iff] at h
      subst h
      rw [mem_support_iff] at hx
      exact absurd (by rw [← constantCoeff_eq]; exact hc) hx
    · exact h
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal]
    have hc : constantCoeff f = 0 := by
      rw [← pow_one (idealOfVars ℕ ℚ), mem_pow_idealOfVars_iff] at hf
      by_contra hne
      have h0 : (0 : ℕ →₀ ℕ) ∈ f.support := by
        rw [mem_support_iff, ← constantCoeff_eq]; exact hne
      have := hf 0 h0
      simp at this
    exact (isNilpotent_of_φ_94_eq_zero (by simpa using hc)).not_isUnit

/-- DART's recorded idempotents `{0, 1}` — `R_94` is local. -/
@[dart_ring_fact]
theorem R_94_idempotents_eq : idempotents R_94 = {0, 1} := by
  dsimp [idempotents]
  ext r
  refine ⟨fun h => IsIdempotentElem.eq_zero_or_one_of_isLocalRing h, ?_⟩
  rintro (rfl | rfl)
  · exact IsIdempotentElem.zero
  · exact IsIdempotentElem.one

/-- `J(R_94)` is the kernel of the augmentation `φ_94 : R_94 → ℚ` (the maximal ideal of the local
ring `R_94`, which is nil). -/
@[dart_ring_fact]
theorem R_94_jacobson_eq : Ring.jacobson R_94 = RingHom.ker φ_94 := by
  ext x
  rw [RingHom.mem_ker]
  constructor
  · intro hx
    by_contra h
    exact RadicalShape.not_isUnit_of_mem_jacobson hx (isUnit_of_φ_94_ne_zero h)
  · intro h
    exact PiNilIndex.mem_jacobson_of_isNilpotent (isNilpotent_of_φ_94_eq_zero h)

/-- **Nilpotents** of `R_94`: the kernel of the augmentation `φ_94 : R_94 → ℚ`. -/
@[dart_ring_fact]
theorem R_94_nilpotents_eq : nilpotents R_94 = (RingHom.ker φ_94 : Set R_94) := by
  ext x
  simp only [nilpotents, Set.mem_ofPred_eq, SetLike.mem_coe, RingHom.mem_ker]
  constructor
  · rintro ⟨n, hn⟩
    have : φ_94 x ^ n = 0 := by rw [← map_pow, hn, map_zero]
    exact pow_eq_zero_iff'.mp this |>.1
  · exact isNilpotent_of_φ_94_eq_zero

@[dart_ring_fact]
theorem R_94_units_eq : units R_94 = (IsLocalRing.maximalIdeal R_94 : Set R_94)ᶜ :=
  units_eq_compl_maximalIdeal R_94

@[dart_ring_fact]
theorem R_94_zeroDivisors_eq : zeroDivisors R_94 = (RingHom.ker φ_94 : Set R_94) := by
  have h : zeroDivisors R_94 = (units R_94)ᶜ :=
    zeroDivisors_eq_compl_units_of_nonunits_nilpotent fun x hx =>
      isNilpotent_of_φ_94_eq_zero (by_contra fun h0 => hx (isUnit_of_φ_94_ne_zero h0))
  rw [h]
  ext x
  simp only [Set.mem_compl_iff, units, Set.mem_ofPred_eq, SetLike.mem_coe, RingHom.mem_ker]
  constructor
  · intro hx
    by_contra h0
    exact hx (isUnit_of_φ_94_ne_zero h0)
  · intro h0 hu
    exact (hu.map φ_94).ne_zero h0

/-- **The prime radical** (`SUBSET_000011`): the nilpotent elements. -/
@[dart_ring_fact]
theorem R_94_primeRadical_eq : (primeRadical R_94 : Set R_94) = (RingHom.ker φ_94 : Set R_94) := by
  rw [primeRadical_eq_nilpotents_of_commRing, R_94_nilpotents_eq]

/-- **The socle** of `RING_000094`: the annihilator of the maximal ideal `(x₁, x₂, …)`.  (`R_94`
is local, so `R_94/J ≅ ℚ` is semisimple and `soc R = r(J)`.) -/
theorem R_94_mem_socle_iff (z : R_94) :
    z ∈ Ring.socle R_94 ↔ ∀ i : ℕ, π_94 (X i) * z = 0 := by
  have hmax : (Ring.jacobson R_94).IsMaximal := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; infer_instance
  let _ := Ideal.Quotient.field (Ring.jacobson R_94)
  rw [socle_eq_rightAnnihilatorIdeal_jacobson, mem_rightAnnihilatorIdeal,
    IsLocalRing.ringJacobson_eq_maximalIdeal, R_94_maximalIdeal_eq, Ideal.map_span]
  constructor
  · intro h i
    exact h _ (Ideal.subset_span ⟨X i, ⟨i, rfl⟩, rfl⟩)
  · intro h j hj
    induction hj using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hy
        exact h i
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul, ha, hb, add_zero]
    | smul r a _ ha => rw [smul_eq_mul, mul_assoc, ha, mul_zero]

/-- `Ring.socle R_94` as a set (`R_94_mem_socle_iff`). -/
@[dart_ring_fact]
theorem R_94_socle_eq :
    (Ring.socle R_94 : Set R_94) = {z : R_94 | ∀ i : ℕ, π_94 (X i) * z = 0} :=
  Set.ext fun y => R_94_mem_socle_iff (z := y)

/-- The right socle of the commutative ring `R_94`, read off the left one (`R_94_socle_eq`). -/
@[dart_ring_fact]
theorem R_94_socle_op_eq :
    (Ring.socle R_94ᵐᵒᵖ : Set R_94ᵐᵒᵖ) = MulOpposite.op '' {z : R_94 | ∀ i : ℕ, π_94 (X i) * z = 0}
      :=
  coe_socle_op_eq _ (R_94_socle_eq)

/-- **The singular ideal** of `RING_000094` is its (nil) maximal ideal `ker φ_94`: nilpotent
elements of a commutative ring are singular, and units are not. -/
theorem R_94_mem_singularIdeal_iff (z : R_94) : z ∈ singularIdeal R_94 ↔ φ_94 z = 0 := by
  constructor
  · intro hz
    by_contra h
    exact not_isUnit_of_mem_singularIdeal hz (isUnit_of_φ_94_ne_zero h)
  · intro h
    exact mem_singularIdeal_of_isNilpotent (isNilpotent_of_φ_94_eq_zero h)

/-- `singularIdeal R_94` as a set (`R_94_mem_singularIdeal_iff`). -/
@[dart_ring_fact]
theorem R_94_singularIdeal_eq :
    (singularIdeal R_94 : Set R_94) = {z : R_94 | φ_94 z = 0} :=
  Set.ext fun y => R_94_mem_singularIdeal_iff (z := y)

/-- The right singular ideal of the commutative ring `R_94`, read off the left one
(`R_94_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_94_singularIdeal_op_eq :
    (singularIdeal R_94ᵐᵒᵖ : Set R_94ᵐᵒᵖ) = MulOpposite.op '' {z : R_94 | φ_94 z = 0} :=
  coe_singularIdeal_op_eq _ (R_94_singularIdeal_eq)

end DartLean
