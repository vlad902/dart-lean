module

public import DartLean.Slop.Rings.R_50.P_63
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Radicals.JacobsonKerNil
public import DartLean.Slop.Rings.R_50.P_23
public import DartLean.Slop.Rings.R_50.P_19
public import DartLean.Slop.QuasiFrobenius.Frobenius
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Field.Basic
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

open Cardinal MvPolynomial
open scoped Pointwise

namespace DartLean

/-- Every element of the Jacobson radical of `R_50` is killed by evaluation at the origin:
`ker ev_50` is a maximal ideal. -/
theorem R_50_ev_eq_zero_of_mem_jacobson {x : R_50} (hx : x ∈ Ring.jacobson R_50) : ev_50 x = 0 := by
  have := R_50_ker_ev_isMaximal
  exact RingHom.mem_ker.mp (Ring.jacobson_le_of_isMaximal (RingHom.ker ev_50) hx)

/-- Any three elements of the maximal ideal of `R_50` have zero product: their lifts lie in
`(x, y, z)`, whose cube is inside the defining ideal (`span_X_pow_three_le_I_50`). -/
theorem R_50_mul_mul_eq_zero {x y z : R_50} (hx : ev_50 x = 0) (hy : ev_50 y = 0)
    (hz : ev_50 z = 0) : x * y * z = 0 := by
  obtain ⟨f, rfl⟩ := π_50_surjective x
  obtain ⟨g, rfl⟩ := π_50_surjective y
  obtain ⟨h, rfl⟩ := π_50_surjective z
  have hf : f ∈ Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℝ)) :=
    mem_span_X_of_eval_zero hx
  have hg : g ∈ Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℝ)) :=
    mem_span_X_of_eval_zero hy
  have hh : h ∈ Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℝ)) :=
    mem_span_X_of_eval_zero hz
  have hmem : f * g * h ∈ I_50 := by
    refine span_X_pow_three_le_I_50 ?_
    have hpow : (Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℝ))) ^ 3
        = (Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℝ)))
          * (Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℝ)))
          * (Ideal.span (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℝ))) := by
      rw [pow_succ, pow_succ, pow_one]
    rw [hpow]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hf hg) hh
  rw [← map_mul, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem

@[dart_ring_fact]
theorem R_50_idempotents_eq : idempotents R_50 = {0, 1} := by
  ext x
  simp only [idempotents, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx'
    have hx : IsIdempotentElem x := hx'
    have hev : ev_50 x * ev_50 x = ev_50 x := by rw [← map_mul, hx]
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp (show IsIdempotentElem (ev_50 x) from hev)
      with h | h
    · left
      obtain ⟨n, hn⟩ := R_50_isNilpotent_of_ev_eq_zero h
      exact IsIdempotentElem.eq_zero_of_isNilpotent hx ⟨n, hn⟩
    · right
      have h1 : ev_50 (1 - x) = 0 := by simp [h]
      obtain ⟨n, hn⟩ := R_50_isNilpotent_of_ev_eq_zero h1
      have h1s : IsIdempotentElem (1 - x) := IsIdempotentElem.one_sub hx
      have h2 := IsIdempotentElem.eq_zero_of_isNilpotent h1s ⟨n, hn⟩
      exact (sub_eq_zero.mp h2).symm
  · rintro (rfl | rfl)
    · exact IsIdempotentElem.zero
    · exact IsIdempotentElem.one

/-- **Nilpotents** of `ℝ[x,y,z]/(x²,y²,xz,yz,z²-xy)`: the kernel of the evaluation at `0`. -/
@[dart_ring_fact]
theorem R_50_nilpotents_eq : nilpotents R_50 = (RingHom.ker ev_50 : Set R_50) := by
  ext x
  simp only [nilpotents, Set.mem_ofPred_eq, SetLike.mem_coe, RingHom.mem_ker]
  constructor
  · rintro ⟨n, hn⟩
    have : ev_50 x ^ n = 0 := by rw [← map_pow, hn, map_zero]
    exact pow_eq_zero_iff'.mp this |>.1
  · exact R_50_isNilpotent_of_ev_eq_zero

/-- `R_50` is left Artinian, so its zero divisors are exactly its non-units. -/
@[dart_ring_fact]
theorem R_50_zeroDivisors_eq : zeroDivisors R_50 = (units R_50)ᶜ := by
  have : IsArtinianRing R_50 := P_63_left_R_50
  exact zeroDivisors_eq_compl_units_of_artinian

/-- **The prime radical** (`SUBSET_000011`): the nilpotent elements. -/
@[dart_ring_fact]
theorem R_50_primeRadical_eq : (primeRadical R_50 : Set R_50) = (RingHom.ker ev_50 : Set R_50) := by
  rw [primeRadical_eq_nilpotents_of_commRing, R_50_nilpotents_eq]

/-- `J(R_50) = ker ev_50`, the maximal ideal `(x, y, z)`. -/
@[dart_ring_fact]
theorem R_50_jacobson_eq : Ring.jacobson R_50 = RingHom.ker ev_50 :=
  jacobson_eq_ker_of_isNilpotent ev_50 ev_50_surjective (le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le)
    (fun x hx => by
      have : x ∈ nilpotents R_50 := by
        rw [R_50_nilpotents_eq]; exact RingHom.mem_ker.mpr hx
      exact this)

/-- The maximal ideal of `R_50` is `ker ev_50 = (x, y, z)`. -/
@[dart_ring_fact]
theorem R_50_maximalIdeal_eq : IsLocalRing.maximalIdeal R_50 = RingHom.ker ev_50 := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact R_50_jacobson_eq

/-- **`SUB_6`**: `R_50` is commutative Artinian local, so its singular ideal is its Jacobson
radical `ker ev_50`. -/
@[dart_ring_fact]
theorem R_50_singularIdeal_eq :
    (singularIdeal R_50 : Set R_50) = (RingHom.ker ev_50 : Set R_50) := by
  rw [coe_singularIdeal_eq_jacobson_of_isArtinianRing_of_isLocalRing, R_50_jacobson_eq]

/-- The right singular ideal of the commutative ring `R_50`, read off the left one
(`R_50_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_50_singularIdeal_op_eq :
    (singularIdeal R_50ᵐᵒᵖ : Set R_50ᵐᵒᵖ) = MulOpposite.op '' (RingHom.ker ev_50 : Set R_50) :=
  coe_singularIdeal_op_eq _ (R_50_singularIdeal_eq)

theorem R_50_mem_units_iff (x : R_50) : x ∈ units R_50 ↔ ev_50 x ≠ 0 :=
  R_50.isUnit_iff_ev_ne_zero

/-- `units R_50` as a set (`R_50_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_50_units_eq :
    (units R_50 : Set R_50) = {x : R_50 | ev_50 x ≠ 0} :=
  Set.ext fun y => R_50_mem_units_iff (x := y)

/-- `xy ≠ 0` in `R_50`: the Frobenius form `λ` takes the value `1` on it. -/
theorem R_50_xy_ne_zero : R_50.xx * R_50.yy ≠ 0 := fun h => by
  have := R_50.lam_xy
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem R_50_ev_xx : ev_50 R_50.xx = 0 := by simp [R_50.xx]
theorem R_50_ev_yy : ev_50 R_50.yy = 0 := by simp [R_50.yy]

/-- **`SUBSET_000008` (socle) for `RING_000050`: `ℝ · xy`.**  `R_50` is a local quasi-Frobenius
ring, so its socle is simple; it contains `xy ≠ 0` because `J · xy ⊆ J³ = 0`. -/
@[dart_ring_fact]
theorem R_50_socle_eq : Ring.socle R_50 = Ideal.span {R_50.xx * R_50.yy} := by
  have : IsArtinianRing R_50 := P_63_left_R_50
  have hinj : Module.Injective R_50 R_50 := R_50.P_19_R_50.2
  have hS : IsAtom (Ring.socle R_50) :=
    isSimpleModule_iff_isAtom.mp (isSimpleModule_socle_of_isLocalRing R_50 hinj)
  have hle : Ideal.span {R_50.xx * R_50.yy} ≤ Ring.socle R_50 := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_socle_iff_of_isArtinianRing]
    intro j hj
    rw [← mul_assoc]
    exact R_50_mul_mul_eq_zero (R_50_ev_eq_zero_of_mem_jacobson hj) R_50_ev_xx R_50_ev_yy
  refine ((hS.le_iff.mp hle).resolve_left fun h => R_50_xy_ne_zero ?_).symm
  have : R_50.xx * R_50.yy ∈ Ideal.span {R_50.xx * R_50.yy} := Ideal.subset_span rfl
  rwa [h, Ideal.mem_bot] at this

/-- The right socle of the commutative ring `R_50`, read off the left one (`R_50_socle_eq`). -/
@[dart_ring_fact]
theorem R_50_socle_op_eq :
    (Ring.socle R_50ᵐᵒᵖ : Set R_50ᵐᵒᵖ) = MulOpposite.op '' (Ideal.span {R_50.xx * R_50.yy} : Set R_50)
      :=
  coe_socle_op_eq _ (congrArg SetLike.coe (R_50_socle_eq))

end DartLean
