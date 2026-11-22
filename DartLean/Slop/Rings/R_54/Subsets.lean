module

public import DartLean.Slop.Rings.R_54.Socle
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Rings.R_54.Properties
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

open TrivSqZeroExt

namespace DartLean

namespace R_54

/-- A unit of `ℤ_(2)` kills no nonzero element of `ℤ(2^∞)`. -/
theorem eq_zero_of_isUnit_smul {a : R_69} (ha : IsUnit a) {m : Zpinf} (h : a • m = 0) : m = 0 := by
  obtain ⟨u, rfl⟩ := ha
  have : ((↑u⁻¹ : R_69) * (u : R_69)) • m = 0 := by rw [mul_smul, h, smul_zero]
  simpa using this

theorem not_isUnit_iff_two_dvd {a : R_69} : ¬ IsUnit a ↔ (2 : R_69) ∣ a := by
  refine ⟨two_dvd_of_not_isUnit, fun h hu ↦ irreducible_two.not_isUnit (isUnit_of_dvd_unit h hu)⟩

theorem smul_half_eq_zero_iff {a : R_69} : a • half = 0 ↔ (2 : R_69) ∣ a := by
  rw [← not_isUnit_iff_two_dvd]
  exact ⟨fun h hu ↦ half_ne_zero (eq_zero_of_isUnit_smul hu h), smul_half_eq_zero_of_not_isUnit⟩

end R_54

/-- **DART's recorded subset `Idempotents = {0, 1}`.**  `(a, m)² = (a, m)` forces `a² = a`, hence
`a ∈ {0, 1}` in the domain `ℤ_(2)`; the second coordinate then reads `0 = m` resp. `2m = m`. -/
@[dart_ring_fact]
theorem R_54_idempotents_eq : idempotents R_54 = {0, 1} := by
  ext x
  simp only [idempotents, Set.mem_ofPred_eq, IsIdempotentElem, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hx
    have hfst : x.fst * x.fst = x.fst := congrArg TrivSqZeroExt.fst hx
    have hsnd : x.fst • x.snd + x.fst • x.snd = x.snd := by
      rw [← R_54.snd_mul' x x, hx]
    have h01 : x.fst = 0 ∨ x.fst = 1 := by
      have h2 : x.fst * (x.fst - 1) = 0 := by linear_combination hfst
      rcases mul_eq_zero.mp h2 with h | h
      · exact Or.inl h
      · exact Or.inr (by linear_combination h)
    rcases h01 with h | h
    · left
      refine TrivSqZeroExt.ext (by rw [h, TrivSqZeroExt.fst_zero]) ?_
      rw [h, zero_smul, add_zero] at hsnd
      rw [← hsnd, TrivSqZeroExt.snd_zero]
    · right
      refine TrivSqZeroExt.ext (by rw [h, TrivSqZeroExt.fst_one]) ?_
      rw [h, one_smul] at hsnd
      have hz : x.snd = 0 := by
        refine add_right_cancel (b := x.snd) ?_
        rw [zero_add]
        exact hsnd
      rw [hz, TrivSqZeroExt.snd_one]
  · rintro (rfl | rfl)
    · exact mul_zero _
    · exact mul_one _

/-- `J(R_54) = 2ℤ_(2) ⋉ V`: `(a, v)` lies in the Jacobson radical iff `2 ∣ a`. -/
theorem R_54_mem_jacobson_iff (z : R_54) :
    z ∈ Ring.jacobson R_54 ↔ (2 : R_69) ∣ z.fst := by
  refine (TrivSqZeroExt.mem_jacobson_iff (R := R_69) (M := Zpinf)).trans ?_
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, DartLean.R_69_maximalIdeal_eq,
    Ideal.mem_span_singleton]

/-- `Ring.jacobson R_54` as a set (`R_54_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_54_jacobson_eq :
    (Ring.jacobson R_54 : Set R_54) = {z : R_54 | (2 : R_69) ∣ z.fst} :=
  Set.ext fun y => R_54_mem_jacobson_iff (z := y)

/-- **Nilpotents** of Clark's trivial extension: the elements with zero `ℤ_(2)`-coordinate. -/
@[dart_ring_fact]
theorem R_54_nilpotents_eq : nilpotents R_54 = {x | TrivSqZeroExt.fst x = 0} :=
  nilpotents_trivSqZeroExt_of_isReduced (R := R_69) (M := Zpinf)

@[dart_ring_fact]
theorem R_54_units_eq : units R_54 = (IsLocalRing.maximalIdeal R_54 : Set R_54)ᶜ :=
  units_eq_compl_maximalIdeal R_54

/-- **The prime radical** (`SUBSET_000011`): the nilpotent elements (`R_54` is commutative). -/
@[dart_ring_fact]
theorem R_54_primeRadical_eq :
    (primeRadical R_54 : Set R_54) = {x | TrivSqZeroExt.fst x = 0} := by
  rw [primeRadical_eq_nilpotents_of_commRing, R_54_nilpotents_eq]

/-- **The maximal ideal** of `R_54`: the elements whose `ℤ_(2)`-coordinate is divisible by `2`. -/
@[dart_ring_fact]
theorem R_54_maximalIdeal_eq :
    (IsLocalRing.maximalIdeal R_54 : Set R_54) = {x | (2 : R_69) ∣ TrivSqZeroExt.fst x} := by
  ext x
  rw [SetLike.mem_coe, ← IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact R_54_mem_jacobson_iff x

theorem R_54_isLeast : ∀ I : Ideal R_54, I ≠ ⊥ →
    Ideal.span ({(inr R_54.half : TrivSqZeroExt R_69 Zpinf)} : Set (TrivSqZeroExt R_69 Zpinf)) ≤ I :=
  isLeast_of_isAtom_of_chain R_54.chain R_54.isAtom_span_half

/-- **`SUB_8`**: the socle of Clark's ring is the minimum nonzero ideal `(0, [1/2])`. -/
@[dart_ring_fact]
theorem R_54_socle_eq :
    Ring.socle R_54 = Ideal.span ({(inr R_54.half : TrivSqZeroExt R_69 Zpinf)} :
      Set (TrivSqZeroExt R_69 Zpinf)) :=
  socle_eq_of_isLeast _ (by rw [Ne, Ideal.span_singleton_eq_bot]; exact R_54.inr_half_ne_zero)
    R_54_isLeast

/-- The right socle of the commutative ring `R_54`, read off the left one (`R_54_socle_eq`). -/
@[dart_ring_fact]
theorem R_54_socle_op_eq :
    (Ring.socle R_54ᵐᵒᵖ : Set R_54ᵐᵒᵖ) = MulOpposite.op ''
      ((Ideal.span ({(inr R_54.half : TrivSqZeroExt R_69 Zpinf)} :
        Set (TrivSqZeroExt R_69 Zpinf)) : Ideal R_54) : Set R_54) :=
  coe_socle_op_eq _ (congrArg SetLike.coe (R_54_socle_eq))

/-- **`SUB_6`**: the singular ideal of Clark's ring is its Jacobson radical `{x | 2 ∣ x.fst}`. -/
@[dart_ring_fact]
theorem R_54_singularIdeal_eq :
    (singularIdeal R_54 : Set R_54) = {x | (2 : R_69) ∣ TrivSqZeroExt.fst x} := by
  ext z
  change z ∈ singularIdeal (TrivSqZeroExt R_69 Zpinf) ↔ (2 : R_69) ∣ TrivSqZeroExt.fst z
  rw [mem_singularIdeal_iff_of_isLeast R_54.inr_half_ne_zero R_54_isLeast, mul_comm,
    R_54.mul_inr', ← R_54.smul_half_eq_zero_iff]
  constructor
  · intro h; simpa using congrArg TrivSqZeroExt.snd h
  · intro h; rw [h]; rfl

/-- The right singular ideal of the commutative ring `R_54`, read off the left one
(`R_54_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_54_singularIdeal_op_eq :
    (singularIdeal R_54ᵐᵒᵖ : Set R_54ᵐᵒᵖ) = MulOpposite.op '' {x | (2 : R_69) ∣ TrivSqZeroExt.fst x}
      :=
  coe_singularIdeal_op_eq _ (R_54_singularIdeal_eq)

/-- **Zero divisors** of Clark's ring: the maximal ideal `{x | 2 ∣ x.fst}`.  If `2 ∣ a`, then `a`
kills `[1/2] ≠ 0`; a unit kills nothing. -/
theorem R_54_mem_zeroDivisors_iff (x : R_54) :
    x ∈ zeroDivisors R_54 ↔ (2 : R_69) ∣ TrivSqZeroExt.fst x := by
  change x ∈ zeroDivisors (TrivSqZeroExt R_69 Zpinf) ↔ _
  rw [mem_zeroDivisors_trivSqZeroExt_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    by_contra hc
    exact hv (R_54.eq_zero_of_isUnit_smul (not_not.mp (R_54.not_isUnit_iff_two_dvd.not.mpr hc)) h)
  · intro h
    exact ⟨_, R_54.half_ne_zero, R_54.smul_half_eq_zero_iff.mpr h⟩

/-- `zeroDivisors R_54` as a set (`R_54_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_54_zeroDivisors_eq :
    (zeroDivisors R_54 : Set R_54) = {x : R_54 | (2 : R_69) ∣ TrivSqZeroExt.fst x} :=
  Set.ext fun y => R_54_mem_zeroDivisors_iff (x := y)

end DartLean
