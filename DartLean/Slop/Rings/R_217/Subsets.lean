module

public import DartLean.Slop.Rings.R_217.Def
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Rings.R_217.Properties

@[expose] public section

namespace DartLean

/-- The same subset as an equality of sets. -/
@[dart_ring_fact]
theorem R_217_jacobson_eq :
    (Ring.jacobson R_217 : Set R_217) = {x | ∃ q : ZMod 2, x = R_217.mk 0 0 q} :=
  Set.ext fun _ => R_217_mem_jacobson_iff_mk

/-- **DART's `SUBSET_000006` for `RING_000217`**: the left singular ideal is `{0}`. -/
@[dart_ring_fact]
theorem R_217_singularIdeal_eq : singularIdeal R_217 = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp R_217_isLeftNonsingular

/-- **DART's `SUBSET_000005` for `RING_000217`**: the right singular ideal is `{0}`. -/
@[dart_ring_fact]
theorem R_217_singularIdeal_op_eq : singularIdeal R_217ᵐᵒᵖ = ⊥ :=
  isLeftNonsingular_iff_singularIdeal_eq_bot.mp R_217_isLeftNonsingular_mop

/-! ### Elementwise subsets of `T_2(𝔽₂)`

An element is `[[a, n], [0, b]] = R_217.mk a b n`; the diagonal `x.fst = (a, b)` controls
units, nilpotents and zero divisors. -/

@[dart_ring_fact]
theorem R_217_units_eq : units R_217 = {x | x.fst.1 = 1 ∧ x.fst.2 = 1} := by
  ext x
  simp only [units, Set.mem_ofPred_eq]
  refine TrivSqZeroExt.isUnit_iff_isUnit_fst.trans (Prod.isUnit_iff.trans ?_)
  have : ∀ a : ZMod 2, IsUnit a ↔ a = 1 := by decide
  rw [this, this]

@[dart_ring_fact]
theorem R_217_nilpotents_eq : nilpotents R_217 = {x | x.fst = 0} := by
  ext x
  simp only [nilpotents, Set.mem_ofPred_eq]
  rw [TrivSqZeroExt.isNilpotent_iff_fst, isNilpotent_iff_pow_card_eq_zero]
  have hc : Nat.card (ZMod 2 × ZMod 2) = 4 := by simp
  have : ∀ p : ZMod 2 × ZMod 2, p ^ 4 = 0 ↔ p = 0 := by decide
  rw [hc]; exact this _

@[dart_ring_fact]
theorem R_217_zeroDivisors_eq :
    zeroDivisors R_217 = {x | x.fst.1 = 0 ∨ x.fst.2 = 0} := by
  rw [zeroDivisors_eq_compl_units_of_finite, R_217_units_eq]
  ext x
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  have : ∀ a b : ZMod 2, ¬ (a = 1 ∧ b = 1) ↔ a = 0 ∨ b = 0 := by decide
  exact this _ _

@[dart_ring_fact]
theorem R_217_idempotents_eq :
    idempotents R_217 = {0, 1, R_217.mk 1 0 0, R_217.mk 1 0 1, R_217.mk 0 1 0, R_217.mk 0 1 1} := by
  ext x
  obtain ⟨a, b, n, rfl⟩ := R_217.exists_mk x
  rw [← R_217.mk_zero, ← R_217.mk_one]
  simp only [idempotents, Set.mem_ofPred_eq, IsIdempotentElem, R_217.mk_mul_mk,
    R_217.mk_eq_mk_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert a b n
  decide

/-- **DART's `SUBSET_000011` for `RING_000217`**: the prime radical is `J = {x | x.fst = 0}`
(`R_217` is 2-primal, so it is the set of nilpotents). -/
@[dart_ring_fact]
theorem R_217_primeRadical_eq : (primeRadical R_217 : Set R_217) = {x | x.fst = 0} := by
  rw [DartLean.T_100030 P_34_R_217, R_217_nilpotents_eq]

theorem R_217_mem_jacobson_op_iff {j : R_217ᵐᵒᵖ} :
    j ∈ Ring.jacobson R_217ᵐᵒᵖ ↔ j.unop.fst = 0 := by
  obtain ⟨y, rfl⟩ := MulOpposite.op_surjective j
  rw [TauCeti.Ring.op_mem_jacobson_mulOpposite_iff, R_217_mem_jacobson_iff]
  rfl

/-- **DART's `SUBSET_000008` for `RING_000217`**: the left socle is `{[[a, m], [0, 0]]}`. -/
@[dart_ring_fact]
theorem R_217_socle_eq : (Ring.socle R_217 : Set R_217) = {x | x.fst.2 = 0} := by
  ext x
  obtain ⟨a, b, n, rfl⟩ := R_217.exists_mk x
  rw [SetLike.mem_coe, mem_socle_iff_of_finite]
  simp only [R_217_mem_jacobson_iff, Set.mem_ofPred_eq, R_217.fst_mk]
  constructor
  · intro h
    have := h (R_217.mk 0 0 1) (by simp)
    rw [R_217.mk_mul_mk, ← R_217.mk_zero, R_217.mk_eq_mk_iff] at this
    simpa using this.2.2
  · intro h j hj
    obtain ⟨a', b', n', rfl⟩ := R_217.exists_mk j
    simp only [R_217.fst_mk, Prod.mk_eq_zero] at hj
    obtain ⟨rfl, rfl⟩ := hj
    rw [R_217.mk_mul_mk, ← R_217.mk_zero, R_217.mk_eq_mk_iff, h]
    simp

/-- **DART's `SUBSET_000007` for `RING_000217`**: the right socle is `{[[0, m], [0, b]]}`. -/
@[dart_ring_fact]
theorem R_217_socle_op_eq :
    (Ring.socle R_217ᵐᵒᵖ : Set R_217ᵐᵒᵖ) = {x | x.unop.fst.1 = 0} := by
  ext x
  obtain ⟨y, rfl⟩ := MulOpposite.op_surjective x
  obtain ⟨a, b, n, rfl⟩ := R_217.exists_mk y
  rw [SetLike.mem_coe, mem_socle_iff_of_finite]
  simp only [R_217_mem_jacobson_op_iff, Set.mem_ofPred_eq, MulOpposite.unop_op, R_217.fst_mk]
  constructor
  · intro h
    have := h (MulOpposite.op (R_217.mk 0 0 1)) (by simp)
    rw [← MulOpposite.op_mul, R_217.mk_mul_mk, ← MulOpposite.op_zero, MulOpposite.op_inj,
      ← R_217.mk_zero, R_217.mk_eq_mk_iff] at this
    simpa using this.2.2
  · intro h j hj
    obtain ⟨j, rfl⟩ := MulOpposite.op_surjective j
    obtain ⟨a', b', n', rfl⟩ := R_217.exists_mk j
    simp only [MulOpposite.unop_op, R_217.fst_mk, Prod.mk_eq_zero] at hj
    obtain ⟨rfl, rfl⟩ := hj
    rw [← MulOpposite.op_mul, R_217.mk_mul_mk, ← MulOpposite.op_zero, MulOpposite.op_inj,
      ← R_217.mk_zero, R_217.mk_eq_mk_iff, h]
    simp

end DartLean
