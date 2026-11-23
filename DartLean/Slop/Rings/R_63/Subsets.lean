module

public import DartLean.Slop.Rings.R_63.Socle
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Rings.R_63.ToInt
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

open TrivSqZeroExt

namespace DartLean

@[dart_ring_fact]
theorem R_63_units_eq : units R_63.{u} = {x | TrivSqZeroExt.fst x = 1 ∨ TrivSqZeroExt.fst x = -1} := by
  ext x
  exact (TrivSqZeroExt.isUnit_iff_isUnit_fst (x := x)).trans Int.isUnit_iff

/-- `J(ℤ ⋉ M) = {x | x.fst = 0}`. -/
@[dart_ring_fact]
theorem R_63_jacobson_eq : (Ring.jacobson R_63.{u} : Set R_63.{u}) = {x | TrivSqZeroExt.fst x = 0} :=
  TrivSqZeroExt.coe_jacobson_eq_of_jacobson_eq_bot (R := ℤ) (M := Pru2.PruferTwo.{u})
    jacobson_int_eq_bot

theorem R_63_smul_e_one_eq_zero_iff (n : ℤ) : n • (Pru2.PruferTwo.e 1 : Pru2.PruferTwo.{u}) = 0 ↔ Even n := by
  rw [Pru2.PruferTwo.smul_e_eq_zero_iff, pow_one, even_iff_two_dvd]

theorem R_63T_mem_singularIdeal_iff (z : R_63T.{u}) :
    z ∈ singularIdeal R_63T.{u} ↔ Even (TrivSqZeroExt.fst z) := by
  rw [mem_singularIdeal_iff_forall]
  constructor
  · intro h
    have he : (TrivSqZeroExt.inr (Pru2.PruferTwo.e 1) : R_63T.{u}) ≠ 0 := by
      intro h0
      have := congrArg TrivSqZeroExt.snd h0
      exact Pru2.PruferTwo.e_one_ne_zero (by simpa using this)
    obtain ⟨r, hr, hr0⟩ := h _ he
    rw [R_63T.mul_inr] at hr hr0
    rw [mul_comm, R_63T.mul_inr] at hr0
    have h1 : (TrivSqZeroExt.fst z * TrivSqZeroExt.fst r) •
        (Pru2.PruferTwo.e 1 : Pru2.PruferTwo.{u}) = 0 := by
      have := congrArg TrivSqZeroExt.snd hr0
      simpa [smul_smul] using this
    have h2 : ¬ Even (TrivSqZeroExt.fst r) := fun hev =>
      hr (by rw [(R_63_smul_e_one_eq_zero_iff _).mpr hev]; simp)
    rw [R_63_smul_e_one_eq_zero_iff] at h1
    rcases Int.even_mul.mp h1 with h3 | h3
    · exact h3
    · exact absurd h3 h2
  · intro heven y hy
    have hmem : (TrivSqZeroExt.inr (Pru2.PruferTwo.e 1) : R_63T.{u}) ∈ Ideal.span {y} :=
      R_63T.socleGen_le _ (by rwa [Ne, Ideal.span_singleton_eq_bot]) (Ideal.subset_span rfl)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
    refine ⟨r, ?_, ?_⟩
    · rw [hr]
      intro h0
      have := congrArg TrivSqZeroExt.snd h0
      exact Pru2.PruferTwo.e_one_ne_zero (by simpa using this)
    · rw [hr, mul_comm, R_63T.mul_inr, (R_63_smul_e_one_eq_zero_iff _).mpr heven]
      simp

/-- **`SUB_6`**: the singular ideal of `T(ℤ, ℤ(2^∞))` is `{x | x.fst even}`. -/
@[dart_ring_fact]
theorem R_63_singularIdeal_eq :
    (singularIdeal R_63.{u} : Set R_63.{u}) = {x | Even (TrivSqZeroExt.fst x)} := by
  ext z
  exact R_63T_mem_singularIdeal_iff z

section
open TrivSqZeroExt
/-- **The prime radical of `RING_000063` is the kernel of the projection `R_63 ↠ ℤ`**, i.e.
`0 ⋉ ℤ(2^∞)`. The kernel is prime (quotient `ℤ` a domain), and it squares to zero in the
commutative ring `R_63`, so it lies in every prime. -/
@[dart_ring_fact]
theorem R_63_primeRadical_eq :
    (primeRadical R_63.{u} : Set R_63.{u}) = (RingHom.ker R_63.toZU.{u} : Set R_63.{u}) := by
  ext x
  constructor
  · intro hx
    have h := mem_primeRadical.mp hx (TwoSidedIdeal.ker R_63.toZU.{u})
      (isPrimeIdeal_ker _)
    simpa [TwoSidedIdeal.mem_ker] using h
  · intro hx
    refine mem_primeRadical.mpr fun P hP => ?_
    have hf : x.fst = 0 := by
      have := congrArg ULift.down (RingHom.mem_ker.mp hx)
      simpa [R_63.toZU_apply] using this
    have key : ∀ y : TrivSqZeroExt ℤ Pru2.PruferTwo.{u}, y.fst = 0 → y * y = 0 := by
      intro y hy
      refine TrivSqZeroExt.ext ?_ ?_ <;> simp [hy]
    have hxx : x * x = 0 := key x hf
    refine (hP.2 x x fun r => ?_).elim id id
    rw [show x * r * x = r * (x * x) by ring, hxx, mul_zero]
    exact P.zero_mem
end

/-- The left socle of `R_63` (`R_63T.socle_eq`). -/
@[dart_ring_fact]
theorem R_63_socle_eq : Ring.socle R_63.{u} = R_63T.socleGen.{u} := R_63T.socle_eq

/-- The right socle of the commutative ring `R_63`, read off the left one (`R_63_socle_eq`). -/
@[dart_ring_fact]
theorem R_63_socle_op_eq :
    (Ring.socle R_63.{u}ᵐᵒᵖ : Set R_63.{u}ᵐᵒᵖ) = MulOpposite.op ''
      SetLike.coe (show Ideal R_63.{u} from R_63T.socleGen.{u}) :=
  coe_socle_op_eq _ (congrArg SetLike.coe (R_63_socle_eq))

end DartLean
