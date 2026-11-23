module

public import DartLean.Slop.Rings.R_218.Def
public import DartLean.Ring
public import DartLean.Slop.Radicals.LocalRingBasic
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraF2Radical
public import DartLean.Slop.MonoidAlgebra.GroupAlgebraStar
public import DartLean.Slop.QuasiFrobenius.FrobeniusAlgebra
public import DartLean.Slop.Framework.StarChirality
public import DartLean.Slop.RingTheorems.T_100450
public import DartLean.Slop.Radicals.FiniteRingData

@[expose] public section

/-! # `R_218 = 𝔽₂[D₄]`: subsets

Everything reduces to `GroupAlgebraF2` (`GroupAlgebraF2CentralInvolution.lean`): an element is a
unit iff its augmentation (the sum of its coefficients, its "weight" mod 2) is nonzero, and
nilpotent iff its augmentation is zero. -/

namespace DartLean

open MonoidAlgebra GroupAlgebraF2

/-- DART's `SUBSET_000004` for `RING_000218`: the idempotents are `{0, 1}`. -/
@[dart_ring_fact]
theorem R_218_idempotents_eq : idempotents R_218 = {0, 1} := by
  ext e
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  exact isIdempotentElem_iff R_218.Aux.data (e : R_218.Aux.A)

/-- The Jacobson radical of `𝔽₂[D₄]` is the augmentation ideal: the elements of even weight. -/
@[dart_ring_fact]
theorem R_218_jacobson_eq :
    Ring.jacobson R_218 = { x : R_218 | x.coeff.sum (fun _ c => c) = 0 } := by
  have h : Ring.jacobson R_218 = augIdeal (DihedralGroup 4) := jacobson_eq_augIdeal R_218.Aux.data
  rw [h]
  ext x
  rw [SetLike.mem_coe, mem_augIdeal, aug_apply]
  rfl

/-- The nilpotents of `𝔽₂[D₄]` are the elements of even weight. -/
@[dart_ring_fact]
theorem R_218_nilpotents_eq :
    nilpotents R_218 = { x : R_218 | x.coeff.sum (fun _ c => c) = 0 } := by
  ext x
  simp only [Set.mem_ofPred_eq, ← aug_apply]
  exact isNilpotent_iff_aug R_218.Aux.data (x : R_218.Aux.A)

/-- The units of `𝔽₂[D₄]` are the elements of odd weight. -/
@[dart_ring_fact]
theorem R_218_units_eq :
    units R_218 = { x : R_218 | x.coeff.sum (fun _ c => c) ≠ 0 } := by
  ext x
  simp only [Set.mem_ofPred_eq, ← aug_apply]
  exact isUnit_iff_aug R_218.Aux.data (x : R_218.Aux.A)

/-- The zero divisors of `𝔽₂[D₄]` are the elements of even weight (they are nilpotent). -/
@[dart_ring_fact]
theorem R_218_zeroDivisors_eq :
    zeroDivisors R_218 = { x : R_218 | x.coeff.sum (fun _ c => c) = 0 } := by
  ext x
  simp only [Set.mem_ofPred_eq, ← aug_apply]
  constructor
  · intro h
    by_contra h0
    exact h ((isUnit_iff_aug R_218.Aux.data (x : R_218.Aux.A)).2 h0).mem_nonZeroDivisors
  · intro h0 hmem
    have hp : (x : R_218.Aux.A) ^ 4 ∈ nonZeroDivisors R_218.Aux.A := pow_mem hmem 4
    rw [pow_four_eq_zero R_218.Aux.data h0] at hp
    exact nonZeroDivisors.ne_zero hp rfl

/-- The unique maximal (left) ideal of the local ring `𝔽₂[D₄]` — the ideal of nonunits — is the
augmentation ideal, the elements of even weight. -/
@[dart_ring_fact]
theorem R_218_maximalIdeal_eq :
    (IsLocalRing.nonunitsIdeal R_218 : Set R_218) =
      { x : R_218 | x.coeff.sum (fun _ c => c) = 0 } := by
  ext x
  rw [SetLike.mem_coe, IsLocalRing.mem_nonunitsIdeal,
    isUnit_iff_aug R_218.Aux.data (x : R_218.Aux.A), not_not, aug_apply]
  rfl

/-- DART's `SUBSET_000008` for `RING_000218`: the left socle of `𝔽₂[D₄]` is
`{0, ∑_{g ∈ D₄} g}`, the span of the norm element (`GroupAlgebraF2.socle_eq_span_normElt`: a
local group algebra is quasi-Frobenius with simple socle, and `{0, N}` is a minimal left
ideal). -/
@[dart_ring_fact]
theorem R_218_socle_eq :
    Ring.socle R_218 =
      Ideal.span ({GroupAlgebraNorm.normElt (ZMod 2) (DihedralGroup 4)} : Set R_218) :=
  GroupAlgebraF2.socle_eq_span_normElt (DihedralGroup 4)

/-- DART's `SUBSET_000007` for `RING_000218`: the right socle of `𝔽₂[D₄]` is also
`{0, ∑_{g ∈ D₄} g}` (transport by the antipode `g ↦ g⁻¹`, which fixes `N`). -/
@[dart_ring_fact]
theorem R_218_socle_op_eq :
    Ring.socle R_218ᵐᵒᵖ = Ideal.span
      ({MulOpposite.op (GroupAlgebraNorm.normElt (ZMod 2) (DihedralGroup 4))} : Set R_218ᵐᵒᵖ) :=
  GroupAlgebraF2.socle_op_eq_span_normElt (DihedralGroup 4)

/-- `𝔽₂[D₄]` is left self-injective (a finite group algebra is quasi-Frobenius). -/
private theorem R_218_P_80_left : P_80.left R_218 :=
  (GroupAlgebraFrobenius.P_19_monoidAlgebra (ZMod 2) (DihedralGroup 4)).2

/-- `𝔽₂[D₄]` is right self-injective (transport by the involution `g ↦ g⁻¹`). -/
private theorem R_218_P_80_right : P_80.right R_218 :=
  RingProperty.right_of_starRing (GroupAlgebraStar.starRing (ZMod 2) (DihedralGroup 4))
    R_218_P_80_left

/-- DART's `SUBSET_000006` for `RING_000218`: the left singular ideal is the augmentation ideal,
the elements of even weight.  `𝔽₂[D₄]` is left self-injective, so its singular ideal is its
Jacobson radical (Utumi, `T_100450_of_P_80_left`). -/
@[dart_ring_fact]
theorem R_218_singularIdeal_eq :
    (singularIdeal R_218 : Set R_218) = { x : R_218 | x.coeff.sum (fun _ c => c) = 0 } := by
  rw [← T_100450_of_P_80_left R_218_P_80_left, R_218_jacobson_eq]

/-- DART's `SUBSET_000005` for `RING_000218`: the right singular ideal is the augmentation ideal
(`𝔽₂[D₄]` is right self-injective, `T_100450_of_P_80_right`). -/
@[dart_ring_fact]
theorem R_218_singularIdeal_op_eq :
    (singularIdeal R_218ᵐᵒᵖ : Set R_218ᵐᵒᵖ) =
      MulOpposite.op '' { x : R_218 | x.coeff.sum (fun _ c => c) = 0 } := by
  rw [← R_218_jacobson_eq, T_100450_of_P_80_right R_218_P_80_right,
    Set.image_preimage_eq _ MulOpposite.op_surjective]

/-- DART's `SUBSET_000011` for `RING_000218`: the prime radical of the finite ring `𝔽₂[D₄]` is its
Jacobson radical, the augmentation ideal. -/
@[dart_ring_fact]
theorem R_218_primeRadical_eq :
    (primeRadical R_218 : Set R_218) = { x : R_218 | x.coeff.sum (fun _ c => c) = 0 } := by
  rw [primeRadical_eq_jacobson_of_finite, R_218_jacobson_eq]

end DartLean
