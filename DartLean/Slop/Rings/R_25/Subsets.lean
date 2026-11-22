module

public import DartLean.Slop.MonoidAlgebra.GroupAlgebraNormOpposite
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraNorm
public import DartLean.Slop.Rings.R_25.Properties
public import DartLean.Ring
public import DartLean.Slop.RingTheorems.T_100448
public import DartLean.RingTheorems.T_8
public import DartLean.Slop.RingTheorems.T_93

@[expose] public section

open Cardinal
open MonoidAlgebra

namespace DartLean

/-! ### The unique maximal ideal (`SUBSET_000010`)

`𝔽₂[Q₈]` is local (`R_25.Aux.instIsLocalRing`) but **noncommutative**, so Mathlib's
`IsLocalRing.maximalIdeal` (`CommSemiring` only) does not apply; its unique maximal *left* ideal
is the ideal of nonunits (`DartLean.IsLocalRing.nonunitsIdeal`, whose maximality and uniqueness
are `DartLean/Slop/Radicals/LocalRingBasic.lean`'s `eq_nonunitsIdeal_of_isMaximal`).  By
`R_25.Aux.isUnit_iff_aug` the nonunits are exactly the augmentation-zero elements — DART's
"elements of even weight", the same set it records for the Jacobson radical, the nilpotents and
the zero divisors. -/

/-- **DART's `SUBSET_000010` for `RING_000025`**: the unique maximal (left) ideal of `𝔽₂[Q₈]` is
the augmentation ideal, the elements of "even weight". -/
@[dart_ring_fact]
theorem R_25_maximalIdeal_eq :
    (IsLocalRing.nonunitsIdeal R_25 : Set R_25) =
      { x : R_25 | x.coeff.sum (fun _ c => c) = 0 } := by
  have : IsLocalRing R_25 := R_25.Aux.instIsLocalRing
  ext x
  rw [SetLike.mem_coe, IsLocalRing.mem_nonunitsIdeal, R_25.Aux.isUnit_iff_aug, not_not,
    R_25.Aux.aug_apply]
  rfl

@[dart_ring_fact]
theorem R_25_jacobson_eq :
    Ring.jacobson R_25 = { x : R_25 | x.coeff.sum (fun _ c => c) = 0 } := by
  have h : Ring.jacobson R_25 = R_25.Aux.augIdeal := R_25.Aux.jacobson_eq_augIdeal
  rw [h]
  ext x
  rw [SetLike.mem_coe, R_25.Aux.mem_augIdeal, R_25.Aux.aug_apply]
  rfl

@[dart_ring_fact]
theorem R_25_nilpotents_eq :
    nilpotents R_25 = { x : R_25 | x.coeff.sum (fun _ c => c) = 0 } := by
  ext x
  simp only [Set.mem_ofPred_eq, ← R_25.Aux.aug_apply]
  exact R_25.Aux.isNilpotent_iff_aug x

/-- The prime radical of `R_25`: its Jacobson radical, which is nilpotent as `R_25` is Artinian
(`T_8`, `T_93`, `T_100448`). -/
@[dart_ring_fact]
theorem R_25_primeRadical_eq :
    (primeRadical R_25 : Set R_25) = { x : R_25 | x.coeff.sum (fun _ c => c) = 0 } := by
  have h21 : P_21 R_25 := by
    have h63 := P_63_left_R_25
    have t8 := T_8 (R := R_25)
    have t93 := T_93 (R := R_25)
    tauto
  exact (T_100448 h21).symm.trans R_25_jacobson_eq

@[dart_ring_fact]
theorem R_25_zeroDivisors_eq :
    zeroDivisors R_25 = { x : R_25 | x.coeff.sum (fun _ c => c) = 0 } := by
  ext x
  simp only [Set.mem_ofPred_eq, ← R_25.Aux.aug_apply]
  constructor
  · intro h
    by_contra h0
    exact h ((R_25.Aux.isUnit_iff_aug x).2 h0).mem_nonZeroDivisors
  · intro h0 hmem
    have hp : (x : R_25.Aux.A) ^ 4 ∈ nonZeroDivisors R_25.Aux.A := pow_mem hmem 4
    rw [R_25.Aux.pow_four_eq_zero h0] at hp
    have : Nontrivial R_25 := (inferInstance : Nontrivial R_25.Aux.A)
    exact nonZeroDivisors.ne_zero hp rfl

@[dart_ring_fact]
theorem R_25_units_eq :
    units R_25 = { x : R_25 | x.coeff.sum (fun _ c => c) ≠ 0 } := by
  ext x
  simp only [Set.mem_ofPred_eq, ← R_25.Aux.aug_apply]
  exact R_25.Aux.isUnit_iff_aug x

@[dart_ring_fact]
theorem R_25_idempotents_eq : idempotents R_25 = {0, 1} := by
  ext x
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  change IsIdempotentElem x ↔ _
  constructor
  · intro he
    by_cases h : R_25.Aux.aug x = 0
    · exact Or.inl (by simpa [he.pow_succ_eq 3] using R_25.Aux.pow_four_eq_zero h)
    · exact Or.inr (((R_25.Aux.isUnit_iff_aug x).2 h).mul_left_cancel (by rw [he, mul_one]))
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

/-- **DART's `SUBSET_000007` / `SUBSET_000008` for `RING_000025`**: the (left) socle of
`𝔽₂[Q₈]` is `{0, ∑_{g ∈ Q₈} g}`, the span of the norm element.

`R·N = {0, N}` is a minimal left ideal (`GroupAlgebraNorm.isAtom_span_normElt`: `x·N = ε(x)·N`
and `𝔽₂` has only the scalars `0, 1`), so it lies inside the socle; and the socle of `𝔽₂[Q₈]` is
itself simple (`P_98_left_R_25`), so the two coincide. -/
@[dart_ring_fact]
theorem R_25_socle_eq :
    Ring.socle R_25 = Ideal.span ({GroupAlgebraNorm.normElt (ZMod 2) (QuaternionGroup 2)} : Set R_25) := by
  have hatom : IsAtom (Ideal.span
      ({GroupAlgebraNorm.normElt (ZMod 2) (QuaternionGroup 2)} : Set R_25)) := by
    refine GroupAlgebraNorm.isAtom_span_normElt (k := ZMod 2) (G := QuaternionGroup 2) fun c => ?_
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with h | h
    · exact Or.inl (by rw [h, zero_smul])
    · exact Or.inr (by rw [h, one_smul])
  have hsoc : IsAtom (Ring.socle R_25) := isSimpleModule_iff_isAtom.mp P_98_left_R_25
  exact ((hsoc.le_iff.mp (le_socle_of_isAtom hatom)).resolve_left hatom.1).symm

/-! # DART's `SUBSET_000007` (right socle) for `RING_000025` = `𝔽₂[Q₈]`

`R_25_socle_eq` computes the **left** socle as `𝔽₂·N = {0, ∑_{g ∈ Q₈} g}`, matching DART's
`SUBSET_000008`.  DART records the same set for the **right** socle
(`SUBSET_000007`), and that needs no new work: the antipode `g ↦ g⁻¹` is an anti-automorphism
fixing `N`, so the isomorphism `𝔽₂[Q₈] ≃+* 𝔽₂[Q₈]ᵐᵒᵖ` carries the left socle onto the socle of
the opposite ring (`GroupAlgebraNorm.socle_op_eq_span_normElt`). -/

/-- **DART's `SUBSET_000007` for `RING_000025`**: the right socle of `𝔽₂[Q₈]` is
`{0, ∑_{g ∈ Q₈} g}`, i.e. `socle R_25ᵐᵒᵖ` is spanned by `op N`. -/
@[dart_ring_fact]
theorem R_25_socle_op_eq :
    Ring.socle R_25ᵐᵒᵖ = Ideal.span
      ({MulOpposite.op (GroupAlgebraNorm.normElt (ZMod 2) (QuaternionGroup 2))} :
        Set R_25ᵐᵒᵖ) :=
  GroupAlgebraNorm.socle_op_eq_span_normElt (ZMod 2) (QuaternionGroup 2) R_25_socle_eq

/-- **DART's `SUBSET_000006` for `RING_000025`**: the left singular ideal of `𝔽₂[Q₈]` is its
Jacobson radical, the elements of even weight (Utumi: `𝔽₂[Q₈]` is self-injective). -/
@[dart_ring_fact]
theorem R_25_singularIdeal_eq :
    (singularIdeal R_25 : Set R_25) = { x : R_25 | x.coeff.sum (fun _ c => c) = 0 } := by
  rw [singularIdeal_eq_jacobson P_80_left_R_25, R_25_jacobson_eq]

/-- **DART's `SUBSET_000005` for `RING_000025`**: the right singular ideal is also `J`, i.e. the
elements of even weight. -/
@[dart_ring_fact]
theorem R_25_singularIdeal_op_eq :
    (singularIdeal R_25ᵐᵒᵖ : Set R_25ᵐᵒᵖ) =
      { x : R_25ᵐᵒᵖ | x.unop.coeff.sum (fun _ c => c) = 0 } := by
  have hinj : Module.Injective R_25ᵐᵒᵖ R_25ᵐᵒᵖ := (P_19.symmetric P_19_R_25).2
  rw [singularIdeal_eq_jacobson hinj]
  ext x
  obtain ⟨x, rfl⟩ := MulOpposite.op_surjective x
  rw [SetLike.mem_coe, TauCeti.Ring.op_mem_jacobson_mulOpposite_iff, ← SetLike.mem_coe,
    R_25_jacobson_eq]
  rfl

end DartLean
