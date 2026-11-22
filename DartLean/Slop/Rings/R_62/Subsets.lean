module

public import DartLean.Slop.Rings.R_62.Def
public import DartLean.Slop.Radicals.NilpotentsLemmas
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Radicals.FiniteRingData
public import DartLean.Slop.Idealization.TrivSqZeroExtLocal
public import DartLean.Slop.Socle.SubsetsOpposite

@[expose] public section

namespace DartLean

/-- **Nilpotents** of the trivial extension `T(ℚ, V)`: the elements with zero `ℚ`-coordinate. -/
@[dart_ring_fact]
theorem R_62_nilpotents_eq (prm : R_62.Param) :
    nilpotents (R_62 prm) = {x | TrivSqZeroExt.fst x = 0} :=
  nilpotents_trivSqZeroExt_of_isReduced (R := ℚ) (M := prm.V)

@[dart_ring_fact]
theorem R_62_units_eq (prm : R_62.Param) : units (R_62 prm) = {x | TrivSqZeroExt.fst x ≠ 0} := by
  ext x
  exact (TrivSqZeroExt.isUnit_iff_isUnit_fst (x := x)).trans isUnit_iff_ne_zero

@[dart_ring_fact]
theorem R_62_zeroDivisors_eq (prm : R_62.Param) :
    zeroDivisors (R_62 prm) = {x | TrivSqZeroExt.fst x = 0} := by
  have : Nontrivial prm.V := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    exact prm.not_finiteDimensional inferInstance
  ext x
  refine (mem_zeroDivisors_trivSqZeroExt_iff (x := x)).trans ?_
  constructor
  · rintro ⟨m, hm, h⟩
    exact (smul_eq_zero.mp h).resolve_right hm
  · intro h
    obtain ⟨m, hm⟩ := exists_ne (0 : prm.V)
    exact ⟨m, hm, by rw [h, zero_smul]⟩

/-- **The prime radical** (`SUBSET_000011`): the nilpotent elements. -/
@[dart_ring_fact]
theorem R_62_primeRadical_eq (prm : R_62.Param) :
    (primeRadical (R_62 prm) : Set (R_62 prm)) = {x | TrivSqZeroExt.fst x = 0} := by
  rw [primeRadical_eq_nilpotents_of_commRing, R_62_nilpotents_eq]

/-- `J(T(ℚ, V)) = {x | x.fst = 0}`. -/
@[dart_ring_fact]
theorem R_62_jacobson_eq (prm : R_62.Param) :
    (Ring.jacobson (R_62 prm) : Set (R_62 prm)) = {x | TrivSqZeroExt.fst x = 0} :=
  TrivSqZeroExt.coe_jacobson_eq_of_jacobson_eq_bot (R := ℚ) (M := prm.V)
    (le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le)

local instance (prm : R_62.Param) : IsLocalRing (R_62 prm) :=
  inferInstanceAs (IsLocalRing (TrivSqZeroExt ℚ prm.V))

/-- The maximal ideal of `T(ℚ, V)` is `{x | x.fst = 0}`. -/
@[dart_ring_fact]
theorem R_62_maximalIdeal_eq (prm : R_62.Param) :
    (IsLocalRing.maximalIdeal (R_62 prm) : Set (R_62 prm)) = {x | TrivSqZeroExt.fst x = 0} := by
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact R_62_jacobson_eq prm

/-- `V` is nonzero, since it is not finite dimensional. -/
theorem R_62_exists_ne_zero (prm : R_62.Param) : ∃ w : prm.V, w ≠ 0 := by
  by_contra h
  push Not at h
  exact prm.not_finiteDimensional (by
    have : Subsingleton prm.V := ⟨fun a b => (h a).trans (h b).symm⟩
    infer_instance)

theorem R_62_mul_eq_zero_of_fst (prm : R_62.Param) {a b : TrivSqZeroExt ℚ prm.V}
    (ha : TrivSqZeroExt.fst a = 0) (hb : TrivSqZeroExt.fst b = 0) : a * b = 0 :=
  TrivSqZeroExt.ext (by simp [ha, hb]) (by simp [TrivSqZeroExt.snd_mul, ha, hb])

theorem R_62_inr_mul_eq_zero_iff (prm : R_62.Param) {w : prm.V} (hw : w ≠ 0)
    (x : TrivSqZeroExt ℚ prm.V) : (TrivSqZeroExt.inr w : TrivSqZeroExt ℚ prm.V) * x = 0 ↔
      TrivSqZeroExt.fst x = 0 := by
  constructor
  · intro h
    have := congrArg TrivSqZeroExt.snd h
    simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, zero_smul,
      zero_add, TrivSqZeroExt.snd_zero] at this
    by_contra hx
    have h2 : TrivSqZeroExt.fst x • w = 0 := by simpa using this
    exact hw ((smul_eq_zero.mp h2).resolve_left hx)
  · intro hx
    exact R_62_mul_eq_zero_of_fst prm (by simp) hx

/-- **`SUB_8`**: the socle of `T(ℚ, V)` is `V = {x | x.fst = 0}`. -/
@[dart_ring_fact]
theorem R_62_socle_eq (prm : R_62.Param) :
    (Ring.socle (R_62 prm) : Set (R_62 prm)) = {x | TrivSqZeroExt.fst x = 0} := by
  have hJ : Ring.jacobson (R_62 prm) = IsLocalRing.maximalIdeal (R_62 prm) :=
    IsLocalRing.ringJacobson_eq_maximalIdeal _
  have hss : IsSemisimpleRing (R_62 prm ⧸ Ring.jacobson (R_62 prm)) := by
    rw [hJ]
    let := Ideal.Quotient.field (IsLocalRing.maximalIdeal (R_62 prm))
    exact inferInstance
  obtain ⟨w, hw⟩ := R_62_exists_ne_zero prm
  ext x
  rw [SetLike.mem_coe, socle_eq_rightAnnihilatorIdeal_jacobson, mem_rightAnnihilatorIdeal]
  change _ ↔ TrivSqZeroExt.fst x = 0
  constructor
  · intro h
    have hmem : (TrivSqZeroExt.inr w : R_62 prm) ∈ Ring.jacobson (R_62 prm) := by
      rw [← SetLike.mem_coe, R_62_jacobson_eq]; simp
    exact (R_62_inr_mul_eq_zero_iff prm hw x).mp (h _ hmem)
  · intro hx j hj
    rw [← SetLike.mem_coe, R_62_jacobson_eq] at hj
    exact R_62_mul_eq_zero_of_fst prm (a := j) (b := x) hj hx

/-- The right socle of the commutative ring `R_62`, read off the left one (`R_62_socle_eq`). -/
@[dart_ring_fact]
theorem R_62_socle_op_eq (prm : R_62.Param) :
    (Ring.socle (R_62 prm)ᵐᵒᵖ : Set (R_62 prm)ᵐᵒᵖ) = MulOpposite.op '' {x | TrivSqZeroExt.fst x = 0}
      :=
  coe_socle_op_eq _ (R_62_socle_eq prm)

/-- **`SUB_6`**: the singular ideal of `T(ℚ, V)` is `V = {x | x.fst = 0}`. -/
@[dart_ring_fact]
theorem R_62_singularIdeal_eq (prm : R_62.Param) :
    (singularIdeal (R_62 prm) : Set (R_62 prm)) = {x | TrivSqZeroExt.fst x = 0} := by
  obtain ⟨w, hw⟩ := R_62_exists_ne_zero prm
  ext z
  rw [SetLike.mem_coe, mem_singularIdeal_iff_forall]
  change _ ↔ TrivSqZeroExt.fst z = 0
  constructor
  · intro h
    by_contra hz
    obtain ⟨r, hr, hr0⟩ := h 1 one_ne_zero
    have hu : IsUnit z := (TrivSqZeroExt.isUnit_iff_isUnit_fst).mpr (isUnit_iff_ne_zero.mpr hz)
    apply hr
    rw [mul_one] at hr0 ⊢
    exact (hu.mul_left_eq_zero).mp (by simpa using hr0)
  · intro hz y hy
    by_cases hy0 : TrivSqZeroExt.fst y = 0
    · refine ⟨1, by simpa using hy, ?_⟩
      rw [one_mul]
      exact R_62_mul_eq_zero_of_fst prm (a := y) (b := z) hy0 hz
    · refine ⟨TrivSqZeroExt.inr w, ?_, ?_⟩
      · intro h0
        exact hy0 ((R_62_inr_mul_eq_zero_iff prm hw y).mp h0)
      · have key : ∀ y' : TrivSqZeroExt ℚ prm.V,
            TrivSqZeroExt.fst ((TrivSqZeroExt.inr w : TrivSqZeroExt ℚ prm.V) * y') = 0 := by
          intro y'; simp
        exact R_62_mul_eq_zero_of_fst prm (key y) hz

/-- The right singular ideal of the commutative ring `R_62`, read off the left one
(`R_62_singularIdeal_eq`). -/
@[dart_ring_fact]
theorem R_62_singularIdeal_op_eq (prm : R_62.Param) :
    (singularIdeal (R_62 prm)ᵐᵒᵖ : Set (R_62 prm)ᵐᵒᵖ) = MulOpposite.op ''
      {x | TrivSqZeroExt.fst x = 0} :=
  coe_singularIdeal_op_eq _ (R_62_singularIdeal_eq prm)

end DartLean
