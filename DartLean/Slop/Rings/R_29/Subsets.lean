module

public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Rings.R_29.Def
public import DartLean.Slop.Rings.R_29.Properties

@[expose] public section

namespace DartLean

/-! # Elementwise subsets of `RING_000029` (Osofsky's `32`-element ring)

An element is `[[a, n], [0, b]] = R_29.mk a b n` with `a, b ∈ ℤ/4` and `n ∈ ℤ/2`.  Everything is
governed by the parities of the diagonal entries `x.fst = (a, b)`. -/

namespace R_29

theorem forall_mk {P : R_29 → Prop} : (∀ y, P y) ↔ ∀ a b n, P (mk a b n) :=
  ⟨fun h a b n => h _, fun h y => by obtain ⟨a, b, n, rfl⟩ := exists_mk y; exact h a b n⟩

theorem exists_mk' {P : R_29 → Prop} : (∃ y, P y) ↔ ∃ a b n, P (mk a b n) :=
  ⟨fun ⟨y, hy⟩ => by obtain ⟨a, b, n, rfl⟩ := exists_mk y; exact ⟨a, b, n, hy⟩,
    fun ⟨a, b, n, h⟩ => ⟨_, h⟩⟩

end R_29

theorem ZMod4_isUnit_iff (a : ZMod 4) : IsUnit a ↔ a.val % 2 = 1 := by
  revert a; decide

@[dart_ring_fact]
theorem R_29_units_eq :
    units R_29 = {x | x.fst.1.val % 2 = 1 ∧ x.fst.2.val % 2 = 1} := by
  ext x
  simp only [units, Set.mem_ofPred_eq]
  refine TrivSqZeroExt.isUnit_iff_isUnit_fst.trans (Prod.isUnit_iff.trans ?_)
  rw [ZMod4_isUnit_iff, ZMod4_isUnit_iff]

@[dart_ring_fact]
theorem R_29_nilpotents_eq :
    nilpotents R_29 = {x | x.fst.1.val % 2 = 0 ∧ x.fst.2.val % 2 = 0} := by
  ext x
  simp only [nilpotents, Set.mem_ofPred_eq]
  rw [TrivSqZeroExt.isNilpotent_iff_fst, isNilpotent_iff_pow_card_eq_zero]
  have hc : Nat.card (ZMod 4 × ZMod 4) = 16 := by simp
  have : ∀ p : ZMod 4 × ZMod 4, p ^ 16 = 0 ↔ p.1.val % 2 = 0 ∧ p.2.val % 2 = 0 := by decide
  rw [hc]; exact this _

@[dart_ring_fact]
theorem R_29_zeroDivisors_eq :
    zeroDivisors R_29 = {x | x.fst.1.val % 2 = 0 ∨ x.fst.2.val % 2 = 0} := by
  rw [zeroDivisors_eq_compl_units_of_finite, R_29_units_eq]
  ext x
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  omega

@[dart_ring_fact]
theorem R_29_idempotents_eq :
    idempotents R_29 = {0, 1, R_29.mk 1 0 0, R_29.mk 1 0 1, R_29.mk 0 1 0, R_29.mk 0 1 1} := by
  ext x
  obtain ⟨a, b, n, rfl⟩ := R_29.exists_mk x
  rw [← R_29.mk_zero, ← R_29.mk_one]
  simp only [idempotents, Set.mem_ofPred_eq, IsIdempotentElem, R_29.mk_mul_mk,
    R_29.mk_eq_mk_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert a b n
  decide

@[dart_ring_fact]
theorem R_29_jacobson_eq :
    (Ring.jacobson R_29 : Set R_29) = {x | x.fst.1.val % 2 = 0 ∧ x.fst.2.val % 2 = 0} := by
  ext x
  obtain ⟨a, b, n, rfl⟩ := R_29.exists_mk x
  rw [SetLike.mem_coe, TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  simp only [R_29.forall_mk, ← R_29.mk_one, R_29.mk_mul_mk, R_29.mk_add_mk, R_29.fst_mk,
    Set.mem_ofPred_eq]
  revert a b n
  decide

@[dart_ring_fact]
theorem R_29_primeRadical_eq :
    (primeRadical R_29 : Set R_29) = {x | x.fst.1.val % 2 = 0 ∧ x.fst.2.val % 2 = 0} := by
  rw [DartLean.T_100030 P_34_R_29, R_29_nilpotents_eq]

theorem R_29_mem_jacobson_iff {x : R_29} :
    x ∈ Ring.jacobson R_29 ↔ x.fst.1.val % 2 = 0 ∧ x.fst.2.val % 2 = 0 := by
  simpa using Set.ext_iff.mp R_29_jacobson_eq x

/-- The left socle of `R_29` is `J(R_29)`. -/
@[dart_ring_fact]
theorem R_29_socle_eq :
    (Ring.socle R_29 : Set R_29) = {x | x.fst.1.val % 2 = 0 ∧ x.fst.2.val % 2 = 0} := by
  ext x
  obtain ⟨a, b, n, rfl⟩ := R_29.exists_mk x
  rw [SetLike.mem_coe, mem_socle_iff_of_finite]
  simp only [R_29_mem_jacobson_iff, R_29.forall_mk, R_29.mk_mul_mk, R_29.fst_mk,
    Set.mem_ofPred_eq, ← R_29.mk_zero, R_29.mk_eq_mk_iff]
  revert a b n
  decide

/-- The right socle of `R_29` is `J(R_29)`. -/
@[dart_ring_fact]
theorem R_29_socle_op_eq :
    (Ring.socle R_29ᵐᵒᵖ : Set R_29ᵐᵒᵖ) =
      {x | x.unop.fst.1.val % 2 = 0 ∧ x.unop.fst.2.val % 2 = 0} := by
  ext x
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  obtain ⟨a, b, n, rfl⟩ := R_29.exists_mk x
  rw [SetLike.mem_coe, op_mem_socle_iff_of_finite]
  simp only [R_29_mem_jacobson_iff, R_29.forall_mk, R_29.mk_mul_mk, R_29.fst_mk,
    Set.mem_ofPred_eq, ← R_29.mk_zero, R_29.mk_eq_mk_iff, MulOpposite.unop_op]
  revert a b n
  decide

/-- The left singular ideal of `R_29` is `J(R_29)`. -/
@[dart_ring_fact]
theorem R_29_singularIdeal_eq :
    (singularIdeal R_29 : Set R_29) = {x | x.fst.1.val % 2 = 0 ∧ x.fst.2.val % 2 = 0} := by
  ext x
  rw [SetLike.mem_coe, mem_singularIdeal_iff_forall, Set.mem_ofPred_eq]
  revert x
  decide +kernel

/-- The right singular ideal of `R_29` is `J(R_29)`. -/
@[dart_ring_fact]
theorem R_29_singularIdeal_op_eq :
    (singularIdeal R_29ᵐᵒᵖ : Set R_29ᵐᵒᵖ) =
      {x | x.unop.fst.1.val % 2 = 0 ∧ x.unop.fst.2.val % 2 = 0} := by
  ext x
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  rw [SetLike.mem_coe, op_mem_singularIdeal_iff_forall]
  simp only [Set.mem_ofPred_eq, MulOpposite.unop_op]
  revert x
  decide +kernel

end DartLean
