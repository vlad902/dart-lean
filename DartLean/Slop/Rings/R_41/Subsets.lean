module

public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Rings.R_41.Coords

@[expose] public section

namespace DartLean

/-! # Elementwise subsets of `RING_000041`

An element is `mk a b c d e`, the matrix `[[a,0,b,c],[0,a,0,d],[0,0,a,0],[0,0,0,e]]` over `𝔽₂`.
The two diagonal entries `a, e` are ring homomorphisms `R_41 → 𝔽₂` and govern units, nilpotents,
the radical and zero divisors. -/

namespace R_41

/-- The `(0,0)` entry, as a ring homomorphism `R_41 → 𝔽₂`. -/
def α : R_41 →+* ZMod 2 where
  toFun x := coord 0 0 x
  map_one' := by rw [← mk_one]; rfl
  map_mul' x y := by
    obtain ⟨a, b, c, d, e, rfl⟩ := exists_mk x
    obtain ⟨a', b', c', d', e', rfl⟩ := exists_mk y
    rw [mk_mul_mk]; rfl
  map_zero' := by rw [← mk_zero]; rfl
  map_add' x y := by
    obtain ⟨a, b, c, d, e, rfl⟩ := exists_mk x
    obtain ⟨a', b', c', d', e', rfl⟩ := exists_mk y
    rw [mk_add_mk]; rfl

/-- The `(3,3)` entry, as a ring homomorphism `R_41 → 𝔽₂`. -/
def ε : R_41 →+* ZMod 2 where
  toFun x := coord 3 3 x
  map_one' := by rw [← mk_one]; rfl
  map_mul' x y := by
    obtain ⟨a, b, c, d, e, rfl⟩ := exists_mk x
    obtain ⟨a', b', c', d', e', rfl⟩ := exists_mk y
    rw [mk_mul_mk]; rfl
  map_zero' := by rw [← mk_zero]; rfl
  map_add' x y := by
    obtain ⟨a, b, c, d, e, rfl⟩ := exists_mk x
    obtain ⟨a', b', c', d', e', rfl⟩ := exists_mk y
    rw [mk_add_mk]; rfl

@[simp] theorem α_mk (a b c d e : ZMod 2) : α (mk a b c d e) = a := rfl
@[simp] theorem ε_mk (a b c d e : ZMod 2) : ε (mk a b c d e) = e := rfl

theorem isUnit_mk_iff (a b c d e : ZMod 2) : IsUnit (mk a b c d e) ↔ a = 1 ∧ e = 1 := by
  rw [isUnit_iff_exists]
  simp only [exists_iff, mk_mul_mk, ← mk_one, mk_eq_mk_iff]
  revert a b c d e
  decide

/-! Coordinate forms of the singular-ideal conditions, split into nested predicates so that each
`Decidable` instance stays small and `decide +kernel` works on `ZMod 2` arithmetic rather than on
`4 × 4` matrices. -/

/-- `r y ≠ 0` and `r y z = 0` for some `r`, in coordinates (`z = (a,…,e)`, `y = (a₁,…,e₁)`). -/
private def LKill (a b c d e a₁ b₁ c₁ d₁ e₁ : ZMod 2) : Prop :=
  ∃ a₂ b₂ c₂ d₂ e₂ : ZMod 2,
    ¬(a₂ * a₁ = 0 ∧ a₂ * b₁ + b₂ * a₁ = 0 ∧ a₂ * c₁ + c₂ * e₁ = 0 ∧ a₂ * d₁ + d₂ * e₁ = 0 ∧
        e₂ * e₁ = 0) ∧
      a₂ * a₁ * a = 0 ∧ a₂ * a₁ * b + (a₂ * b₁ + b₂ * a₁) * a = 0 ∧
      a₂ * a₁ * c + (a₂ * c₁ + c₂ * e₁) * e = 0 ∧ a₂ * a₁ * d + (a₂ * d₁ + d₂ * e₁) * e = 0 ∧
      e₂ * e₁ * e = 0

private instance (a b c d e a₁ b₁ c₁ d₁ e₁ : ZMod 2) :
    Decidable (LKill a b c d e a₁ b₁ c₁ d₁ e₁) := by
  unfold LKill; infer_instance

/-- `y r ≠ 0` and `z y r = 0` for some `r`, in coordinates. -/
private def RKill (a b c d e a₁ b₁ c₁ d₁ e₁ : ZMod 2) : Prop :=
  ∃ a₂ b₂ c₂ d₂ e₂ : ZMod 2,
    ¬(a₁ * a₂ = 0 ∧ a₁ * b₂ + b₁ * a₂ = 0 ∧ a₁ * c₂ + c₁ * e₂ = 0 ∧ a₁ * d₂ + d₁ * e₂ = 0 ∧
        e₁ * e₂ = 0) ∧
      a * (a₁ * a₂) = 0 ∧ a * (a₁ * b₂ + b₁ * a₂) + b * (a₁ * a₂) = 0 ∧
      a * (a₁ * c₂ + c₁ * e₂) + c * (e₁ * e₂) = 0 ∧ a * (a₁ * d₂ + d₁ * e₂) + d * (e₁ * e₂) = 0 ∧
      e * (e₁ * e₂) = 0

private instance (a b c d e a₁ b₁ c₁ d₁ e₁ : ZMod 2) :
    Decidable (RKill a b c d e a₁ b₁ c₁ d₁ e₁) := by
  unfold RKill; infer_instance

private def LSing (a b c d e : ZMod 2) : Prop :=
  ∀ a₁ b₁ c₁ d₁ e₁ : ZMod 2,
    ¬(a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ d₁ = 0 ∧ e₁ = 0) → LKill a b c d e a₁ b₁ c₁ d₁ e₁

private instance (a b c d e : ZMod 2) : Decidable (LSing a b c d e) := by
  unfold LSing; infer_instance

private def RSing (a b c d e : ZMod 2) : Prop :=
  ∀ a₁ b₁ c₁ d₁ e₁ : ZMod 2,
    ¬(a₁ = 0 ∧ b₁ = 0 ∧ c₁ = 0 ∧ d₁ = 0 ∧ e₁ = 0) → RKill a b c d e a₁ b₁ c₁ d₁ e₁

private instance (a b c d e : ZMod 2) : Decidable (RSing a b c d e) := by
  unfold RSing; infer_instance

private theorem lSing_iff : ∀ a b c d e : ZMod 2, LSing a b c d e ↔ a = 0 ∧ e = 0 := by
  decide +kernel

private theorem rSing_iff : ∀ a b c d e : ZMod 2, RSing a b c d e ↔
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∨ a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  decide +kernel

end R_41

@[dart_ring_fact]
theorem R_41_units_eq : units R_41 = {x | R_41.α x = 1 ∧ R_41.ε x = 1} := by
  ext x
  obtain ⟨a, b, c, d, e, rfl⟩ := R_41.exists_mk x
  simp only [units, Set.mem_ofPred_eq, R_41.isUnit_mk_iff, R_41.α_mk, R_41.ε_mk]

@[dart_ring_fact]
theorem R_41_nilpotents_eq : nilpotents R_41 = {x | R_41.α x = 0 ∧ R_41.ε x = 0} := by
  ext x
  obtain ⟨a, b, c, d, e, rfl⟩ := R_41.exists_mk x
  simp only [nilpotents, Set.mem_ofPred_eq, R_41.α_mk, R_41.ε_mk]
  constructor
  · intro h
    exact ⟨(h.map R_41.α).eq_zero, (h.map R_41.ε).eq_zero⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨2, ?_⟩
    rw [pow_two, R_41.mk_mul_mk, ← R_41.mk_zero, R_41.mk_eq_mk_iff]
    simp

@[dart_ring_fact]
theorem R_41_zeroDivisors_eq : zeroDivisors R_41 = {x | R_41.α x = 0 ∨ R_41.ε x = 0} := by
  rw [zeroDivisors_eq_compl_units_of_finite, R_41_units_eq]
  ext x
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
  have : ∀ a e : ZMod 2, ¬ (a = 1 ∧ e = 1) ↔ a = 0 ∨ e = 0 := by decide
  exact this _ _

theorem R_41_mem_idempotents_iff (a b c d e : ZMod 2) :
    R_41.mk a b c d e ∈ idempotents R_41 ↔ b = 0 ∧ (a = e → c = 0 ∧ d = 0) := by
  simp only [idempotents, Set.mem_ofPred_eq, IsIdempotentElem, R_41.mk_mul_mk,
    R_41.mk_eq_mk_iff]
  revert a b c d e
  decide

theorem R_41_mem_jacobson_iff (a b c d e : ZMod 2) :
    R_41.mk a b c d e ∈ Ring.jacobson R_41 ↔ a = 0 ∧ e = 0 := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  simp only [R_41.forall_iff, ← R_41.mk_one, R_41.mk_mul_mk, R_41.mk_add_mk, R_41.isUnit_mk_iff, forall_const]
  clear b c d
  revert a e
  decide

@[dart_ring_fact]
theorem R_41_jacobson_eq :
    (Ring.jacobson R_41 : Set R_41) = {x | R_41.α x = 0 ∧ R_41.ε x = 0} := by
  ext x
  obtain ⟨a, b, c, d, e, rfl⟩ := R_41.exists_mk x
  simp only [SetLike.mem_coe, R_41_mem_jacobson_iff, Set.mem_ofPred_eq, R_41.α_mk, R_41.ε_mk]

/-- The prime radical of the (Artinian) ring `R_41` is its Jacobson radical. -/
@[dart_ring_fact]
theorem R_41_primeRadical_eq :
    (primeRadical R_41 : Set R_41) = {x | R_41.α x = 0 ∧ R_41.ε x = 0} := by
  rw [primeRadical_eq_jacobson_of_finite, R_41_jacobson_eq]

/-- The left socle of `R_41` is `J`. -/
@[dart_ring_fact]
theorem R_41_socle_eq :
    (Ring.socle R_41 : Set R_41) = {x | R_41.α x = 0 ∧ R_41.ε x = 0} := by
  ext x
  obtain ⟨a, b, c, d, e, rfl⟩ := R_41.exists_mk x
  rw [SetLike.mem_coe, mem_socle_iff_of_finite]
  simp only [R_41.forall_iff, R_41_mem_jacobson_iff, R_41.mk_mul_mk, Set.mem_ofPred_eq, R_41.α_mk,
    R_41.ε_mk, ← R_41.mk_zero, R_41.mk_eq_mk_iff]
  revert a b c d e
  decide

/-- The right socle of `R_41` is `{x | a = 0}` (16 elements). -/
@[dart_ring_fact]
theorem R_41_socle_op_eq :
    (Ring.socle R_41ᵐᵒᵖ : Set R_41ᵐᵒᵖ) = {x | R_41.α x.unop = 0} := by
  ext x
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  obtain ⟨a, b, c, d, e, rfl⟩ := R_41.exists_mk x
  rw [SetLike.mem_coe, op_mem_socle_iff_of_finite]
  simp only [R_41.forall_iff, R_41_mem_jacobson_iff, R_41.mk_mul_mk, Set.mem_ofPred_eq,
    MulOpposite.unop_op, R_41.α_mk, ← R_41.mk_zero, R_41.mk_eq_mk_iff]
  revert a b c d e
  decide

/-- The left singular ideal of `R_41` is `J`. -/
@[dart_ring_fact]
theorem R_41_singularIdeal_eq :
    (singularIdeal R_41 : Set R_41) = {x | R_41.α x = 0 ∧ R_41.ε x = 0} := by
  ext x
  obtain ⟨a, b, c, d, e, rfl⟩ := R_41.exists_mk x
  rw [SetLike.mem_coe, mem_singularIdeal_iff_forall, Set.mem_ofPred_eq]
  simp only [R_41.forall_iff, R_41.exists_iff, R_41.mk_mul_mk, ne_eq, ← R_41.mk_zero,
    R_41.mk_eq_mk_iff, R_41.α_mk, R_41.ε_mk]
  exact R_41.lSing_iff a b c d e

/-- The right singular ideal of `R_41` is the two-element set `{0, [[0,1],[0,0]]-type element}`. -/
@[dart_ring_fact]
theorem R_41_singularIdeal_op_eq :
    (singularIdeal R_41ᵐᵒᵖ : Set R_41ᵐᵒᵖ) = {0, MulOpposite.op (R_41.mk 0 1 0 0 0)} := by
  ext x
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  rw [SetLike.mem_coe, op_mem_singularIdeal_iff_forall, ← MulOpposite.op_zero,
    Set.mem_insert_iff, Set.mem_singleton_iff, MulOpposite.op_inj, MulOpposite.op_inj]
  obtain ⟨a, b, c, d, e, rfl⟩ := R_41.exists_mk x
  simp only [R_41.forall_iff, R_41.exists_iff, R_41.mk_mul_mk, ne_eq, ← R_41.mk_zero,
    R_41.mk_eq_mk_iff]
  exact R_41.rSing_iff a b c d e

/-- **Idempotents** (`SUBSET_000004`) of `RING_000041` (ten elements): `mk a b c d e` with `b = 0`
and `c = d = 0` whenever `a = e`. -/
@[dart_ring_fact]
theorem R_41_idempotents_eq :
    idempotents R_41 =
      {x | ∃ a b c d e, x = R_41.mk a b c d e ∧ b = 0 ∧ (a = e → c = 0 ∧ d = 0)} := by
  ext x
  obtain ⟨a, b, c, d, e, rfl⟩ := R_41.exists_mk x
  rw [R_41_mem_idempotents_iff]
  constructor
  · intro h
    exact ⟨a, b, c, d, e, rfl, h⟩
  · rintro ⟨a', b', c', d', e', heq, h⟩
    rw [R_41.mk_eq_mk_iff] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    exact h

end DartLean
