module

public import DartLean.Slop.Rings.R_49.Def
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_49_idempotents_eq : idempotents R_49 = {0, 1} := by
  dsimp [R_49, idempotents]
  ext e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro he
    have he' : e * e = e := he
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with hu | hu
    · right
      have h0 : e * (e - 1) = 0 := by linear_combination he'
      exact sub_eq_zero.mp ((IsUnit.mul_right_eq_zero hu).mp h0)
    · left
      have h0 : e * (1 - e) = 0 := by linear_combination -he'
      exact (IsUnit.mul_left_eq_zero hu).mp h0
  · rintro (rfl | rfl) <;> simp [IsIdempotentElem]

/-- **Nilpotents** of `ℝ[x]/(x²)`: the elements with zero constant term. -/
@[dart_ring_fact]
theorem R_49_nilpotents_eq : nilpotents R_49 = {x | TrivSqZeroExt.fst x = 0} :=
  nilpotents_trivSqZeroExt_of_isReduced (R := ℝ) (M := ℝ)

@[dart_ring_fact]
theorem R_49_units_eq : units R_49 = {x | TrivSqZeroExt.fst x ≠ 0} := by
  ext x
  change IsUnit (x : DualNumber ℝ) ↔ _
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simp only [isUnit_iff_ne_zero, ne_eq]
  exact Iff.rfl

@[dart_ring_fact]
theorem R_49_zeroDivisors_eq : zeroDivisors R_49 = {x | TrivSqZeroExt.fst x = 0} := by
  rw [zeroDivisors_eq_compl_units_of_artinian, R_49_units_eq]
  ext x
  exact not_not

/-- **The prime radical** (`SUBSET_000011`): the nilpotent elements (`R_49` is commutative). -/
@[dart_ring_fact]
theorem R_49_primeRadical_eq :
    (primeRadical R_49 : Set R_49) = {x | TrivSqZeroExt.fst x = 0} := by
  rw [primeRadical_eq_nilpotents_of_commRing, R_49_nilpotents_eq]

/-- `J(ℝ[ε]) = {x | x.fst = 0}`, the ideal `(ε)`. -/
@[dart_ring_fact]
theorem R_49_jacobson_eq : (Ring.jacobson R_49 : Set R_49) = {x | TrivSqZeroExt.fst x = 0} :=
  TrivSqZeroExt.coe_jacobson_eq_of_jacobson_eq_bot (R := ℝ) (M := ℝ)
    (le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le)

local instance : IsLocalRing R_49 := inferInstanceAs (IsLocalRing (TrivSqZeroExt ℝ ℝ))

/-- The maximal ideal of `ℝ[ε]` is `(ε)`. -/
@[dart_ring_fact]
theorem R_49_maximalIdeal_eq :
    (IsLocalRing.maximalIdeal R_49 : Set R_49) = {x | TrivSqZeroExt.fst x = 0} := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact R_49_jacobson_eq

theorem eps_49_mul_eq_zero_iff (x : R_49) : eps_49 * x = 0 ↔ TrivSqZeroExt.fst x = 0 := by
  have key : ∀ y : DualNumber ℝ, DualNumber.eps * y = 0 ↔ TrivSqZeroExt.fst y = 0 := by
    intro y
    constructor
    · intro h
      have := congrArg TrivSqZeroExt.snd h
      simpa [TrivSqZeroExt.snd_mul] using this
    · intro h
      refine TrivSqZeroExt.ext (by simp) ?_
      simp [TrivSqZeroExt.snd_mul, h]
  exact key x

theorem mem_span_eps_49_iff (x : R_49) :
    x ∈ Ideal.span {eps_49} ↔ TrivSqZeroExt.fst x = 0 := by
  rw [Ideal.mem_span_singleton']
  have key1 : ∀ c : DualNumber ℝ, TrivSqZeroExt.fst (c * DualNumber.eps) = 0 := by
    intro c; simp
  have key2 : ∀ y : DualNumber ℝ, TrivSqZeroExt.fst y = 0 →
      (algebraMap ℝ (DualNumber ℝ) (TrivSqZeroExt.snd y)) * DualNumber.eps = y := by
    intro y h
    refine TrivSqZeroExt.ext (by simp [h]) ?_
    simp [Algebra.algebraMap_eq_smul_one]
  constructor
  · rintro ⟨c, rfl⟩
    exact key1 c
  · intro h
    exact ⟨algebraMap ℝ (DualNumber ℝ) (TrivSqZeroExt.snd x), key2 x h⟩

/-- **`SUB_8`**: the socle of `ℝ[x]/(x²)` is `(x)`. -/
@[dart_ring_fact]
theorem R_49_socle_eq : Ring.socle R_49 = Ideal.span {eps_49} := by
  ext x
  rw [mem_socle_iff_of_isArtinianRing, mem_span_eps_49_iff]
  constructor
  · intro h
    refine (eps_49_mul_eq_zero_iff x).mp (h eps_49 ?_)
    rw [← SetLike.mem_coe, R_49_jacobson_eq]
    change TrivSqZeroExt.fst eps_49 = 0
    simp [eps_49]
  · intro hx j hj
    rw [← SetLike.mem_coe, R_49_jacobson_eq] at hj
    have hj' : TrivSqZeroExt.fst j = 0 := hj
    have key : ∀ j x : DualNumber ℝ, TrivSqZeroExt.fst j = 0 → TrivSqZeroExt.fst x = 0 →
        j * x = 0 := by
      intro j x hj hx
      refine TrivSqZeroExt.ext (by simp [hx, hj]) ?_
      simp [TrivSqZeroExt.snd_mul, hx, hj]
    exact key j x hj' hx

/-- The right socle of the commutative ring `R_49`, read off the left one (`R_49_socle_eq`). -/
@[dart_ring_fact]
theorem R_49_socle_op_eq :
    (Ring.socle R_49ᵐᵒᵖ : Set R_49ᵐᵒᵖ) = MulOpposite.op '' (Ideal.span {eps_49} : Set R_49) :=
  coe_socle_op_eq _ (congrArg SetLike.coe (R_49_socle_eq))

/-- **`SUB_6`**: the left singular ideal of `ℝ[x]/(x²)` is `(x)`. -/
@[dart_ring_fact]
theorem R_49_singularIdeal_eq :
    (singularIdeal R_49 : Set R_49) = {x | TrivSqZeroExt.fst x = 0} := by
  ext z
  rw [SetLike.mem_coe, mem_singularIdeal_iff_socle_mul_of_isArtinianRing, R_49_socle_eq]
  change _ ↔ TrivSqZeroExt.fst z = 0
  rw [← eps_49_mul_eq_zero_iff]
  constructor
  · intro h
    exact h _ (Ideal.mem_span_singleton_self _)
  · intro h s hs
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hs
    rw [mul_assoc, h, mul_zero]

/-- The right singular ideal of the commutative ring `R_49`, read off the left one
(`R_49_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_49_singularIdeal_op_eq :
    (singularIdeal R_49ᵐᵒᵖ : Set R_49ᵐᵒᵖ) = MulOpposite.op '' {x | TrivSqZeroExt.fst x = 0} :=
  coe_singularIdeal_op_eq _ (R_49_singularIdeal_eq)

end DartLean
