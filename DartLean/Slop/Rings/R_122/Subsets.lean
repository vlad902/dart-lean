module

public import DartLean.Slop.Rings.R_122.P_78
public import DartLean.Slop.Socle.MinIdealSocle
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

open _root_.DartLean.TrivSqZeroExt

namespace DartLean

/-- **DART's recorded subset `Idempotents = {0, 1}`.**  `(a, m)² = (a, m)` forces `a² = a`, hence
`a ∈ {0, 1}` in `ℤ_[2]`; the second coordinate then reads `0 = m` resp. `2m = m`. -/
@[dart_ring_fact]
theorem R_122_idempotents_eq : idempotents R_122 = {0, 1} := by
  ext x
  simp only [idempotents, Set.mem_ofPred_eq, IsIdempotentElem, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hx
    have hfst : x.fst * x.fst = x.fst := congrArg TrivSqZeroExt.fst hx
    have hsnd : x.fst • x.snd + x.fst • x.snd = x.snd := by
      rw [← R_122.snd_mul' x x, hx]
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
  · rintro (rfl | rfl) <;> simp

/-- **Nilpotents** of the trivial extension `ℤ_2 ⋉ ℤ(2^∞)`: the elements with zero `ℤ_2`-coordinate. -/
@[dart_ring_fact]
theorem R_122_nilpotents_eq : nilpotents R_122 = {x | TrivSqZeroExt.fst x = 0} :=
  nilpotents_trivSqZeroExt_of_isReduced (R := ℤ_[2]) (M := Zpinf)

@[dart_ring_fact]
theorem R_122_units_eq : units R_122 = (IsLocalRing.maximalIdeal R_122 : Set R_122)ᶜ :=
  units_eq_compl_maximalIdeal R_122

@[dart_ring_fact]
theorem R_122_zeroDivisors_eq :
    zeroDivisors R_122 = {x | (2 : ℤ_[2]) ∣ _root_.TrivSqZeroExt.fst x} := by
  ext x
  refine (mem_zeroDivisors_trivSqZeroExt_iff (x := x)).trans ?_
  constructor
  · rintro ⟨m, hm, h⟩
    by_contra hnd
    have hnorm : ‖(_root_.TrivSqZeroExt.fst x : ℤ_[2])‖ = 1 := by
      have h1 : ¬ ‖(_root_.TrivSqZeroExt.fst x : ℤ_[2])‖ < 1 := fun hlt =>
        hnd (by exact_mod_cast (PadicInt.norm_lt_one_iff_dvd _).mp hlt)
      exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp h1)
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    apply hm
    change Zpinf.mk q = 0
    have h2 : Zpinf.mk (((_root_.TrivSqZeroExt.fst x : ℤ_[2]) : ℚ_[2]) * q) = 0 := by
      rw [← Zpinf.smul_mk]; exact h
    rw [Zpinf.mk_eq_zero_iff, norm_mul] at h2
    rw [Zpinf.mk_eq_zero_iff]
    simpa [hnorm] using h2
  · rintro ⟨b, hb⟩
    refine ⟨Zpinf.mk ((2 : ℚ_[2])⁻¹), ?_, ?_⟩
    · rw [Ne, Zpinf.mk_eq_zero_iff, not_le, norm_inv, Zpinf.norm_two]
      norm_num
    · change _root_.TrivSqZeroExt.fst x • Zpinf.mk ((2 : ℚ_[2])⁻¹) = 0
      rw [Zpinf.smul_mk, Zpinf.mk_eq_zero_iff, hb]
      have : (((2 * b : ℤ_[2])) : ℚ_[2]) * (2 : ℚ_[2])⁻¹ = (b : ℚ_[2]) := by
        rw [PadicInt.coe_mul]
        have h2 : (((2 : ℤ_[2])) : ℚ_[2]) = 2 := rfl
        rw [h2]; field_simp
      rw [this]
      exact PadicInt.norm_le_one b

/-- **The prime radical** (`SUBSET_000011`): the nilpotent elements (`R_122` is commutative). -/
@[dart_ring_fact]
theorem R_122_primeRadical_eq :
    (primeRadical R_122 : Set R_122) = {x | TrivSqZeroExt.fst x = 0} := by
  rw [primeRadical_eq_nilpotents_of_commRing, R_122_nilpotents_eq]

/-- `J(ℤ_2 ⋉ ℤ(2^∞))`: the elements whose `ℤ_2`-coordinate is divisible by `2`. -/
theorem R_122_mem_jacobson_iff (x : R_122) :
    x ∈ Ring.jacobson R_122 ↔ (2 : ℤ_[2]) ∣ TrivSqZeroExt.fst x := by
  refine (TrivSqZeroExt.mem_jacobson_iff (R := ℤ_[2]) (M := Zpinf) (x := x)).trans ?_
  have h : Ring.jacobson ℤ_[2] = Ideal.span {(2 : ℤ_[2])} := by
    have := PadicInt.maximalIdeal_eq_span_p (p := 2)
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact this
  rw [h, Ideal.mem_span_singleton]

/-- `Ring.jacobson R_122` as a set (`R_122_mem_jacobson_iff`). -/
@[dart_ring_fact]
theorem R_122_jacobson_eq :
    (Ring.jacobson R_122 : Set R_122) = {x : R_122 | (2 : ℤ_[2]) ∣ TrivSqZeroExt.fst x} :=
  Set.ext fun y => R_122_mem_jacobson_iff (x := y)

/-- The maximal ideal of `ℤ_2 ⋉ ℤ(2^∞)`. -/
@[dart_ring_fact]
theorem R_122_maximalIdeal_eq :
    (IsLocalRing.maximalIdeal R_122 : Set R_122) = {x | (2 : ℤ_[2]) ∣ TrivSqZeroExt.fst x} := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
  ext x
  exact R_122_mem_jacobson_iff x

/-- **`SUB_6`**: the singular ideal of `T(ℤ₂, ℤ(2^∞))` is its Jacobson radical `{x | 2 ∣ x.fst}`. -/
@[dart_ring_fact]
theorem R_122_singularIdeal_eq :
    (singularIdeal R_122 : Set R_122) = {x | (2 : ℤ_[2]) ∣ TrivSqZeroExt.fst x} := by
  ext z
  change z ∈ singularIdeal (TrivSqZeroExt ℤ_[2] Zpinf) ↔ (2 : ℤ_[2]) ∣ TrivSqZeroExt.fst z
  rw [mem_singularIdeal_iff_of_isLeast R_122.soc_ne_zero
    (fun I hI => (Ideal.span_singleton_le_iff_mem _).mpr (R_122.soc_mem_of_ne_bot hI)),
    R_122.soc, R_122.inr_mul, R_122.inr_eq_zero_iff, Zpinf.smul_gen_eq_zero_iff, pow_one,
    Ideal.mem_span_singleton]

/-- The right singular ideal of the commutative ring `R_122`, read off the left one
(`R_122_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_122_singularIdeal_op_eq :
    (singularIdeal R_122ᵐᵒᵖ : Set R_122ᵐᵒᵖ) = MulOpposite.op ''
      {x | (2 : ℤ_[2]) ∣ TrivSqZeroExt.fst x} :=
  coe_singularIdeal_op_eq _ (R_122_singularIdeal_eq)

/-- **`SUB_8`**: the socle of `T(ℤ₂, ℤ(2^∞))` is the minimum nonzero ideal `(0, 1/2)`. -/
@[dart_ring_fact]
theorem R_122_socle_eq : Ring.socle R_122 = Ideal.span {R_122.soc} :=
  socle_eq_of_isLeast _
    (fun h => R_122.soc_ne_zero (Ideal.span_singleton_eq_bot.mp h))
    (fun _ hI => (Ideal.span_singleton_le_iff_mem _).mpr (R_122.soc_mem_of_ne_bot hI))

/-- The right socle of the commutative ring `R_122`, read off the left one (`R_122_socle_eq`). -/
@[dart_ring_fact]
theorem R_122_socle_op_eq :
    (Ring.socle R_122ᵐᵒᵖ : Set R_122ᵐᵒᵖ) = MulOpposite.op ''
      ((Ideal.span {R_122.soc} : Ideal R_122) : Set R_122) :=
  coe_socle_op_eq _ (congrArg SetLike.coe (R_122_socle_eq))

end DartLean
