module

public import DartLean.Slop.Completion.CompleteFiltration

@[expose] public section

/-! # Transfer of power series over a bounded subalgebra of the fraction field

Let `A` be a commutative ring which is complete and separated along a filtration `K`
(`IsFiltComplete I K`), let `L` be a field with a faithful `A`-algebra structure (e.g. the
fraction field), and let `a : A` with `aⁿ ∈ K n`. Let `B` be an `A`-subalgebra of `L` which is
*bounded*: there is `c ≠ 0` in `A` with `c • B ⊆ A`.

The **transfer map** `IsFiltComplete.transfer hK ha hc0 hc : B⟦X⟧ →+* L` is
`F ↦ c⁻¹ · evalK_a (c F)`, where `c F ∈ A⟦X⟧` is computed coefficientwise
(`transferSeries`). It sends `X ↦ a` (`transfer_X`), restricts to the inclusion on constants
(`transfer_C`), and satisfies `c · transfer F ∈ A` (`algebraMap_mul_transfer_mem_range`).

Used for `p1_of_isLocalFiltComplete` (`DartLean.Slop.RingProperties.P_119.CompleteP1`), new: every
complete integrally closed local domain satisfies condition (P_1) of D. F. Anderson, D. E. Dobbs,
M. Roitman, "When is a power series ring n-root closed?", J. Pure Appl. Algebra 114 (1997)
111–131. Infrastructure for `MP_14 P_119`. -/

namespace DartLean

open PowerSeries

variable {A : Type*} [CommRing A] {L : Type*} [Field L] [Algebra A L]

section Lift

variable {B : Subalgebra A L} {c : A}

/-- The coefficientwise lift `x ↦ c x ∈ A` for `x` in a subalgebra `B` with `c B ⊆ A`. -/
noncomputable def transferLift (hc : ∀ x ∈ B, algebraMap A L c * x ∈ (algebraMap A L).range)
    (x : B) : A :=
  (hc x x.property).choose

theorem algebraMap_transferLift (hc : ∀ x ∈ B, algebraMap A L c * x ∈ (algebraMap A L).range)
    (x : B) : algebraMap A L (transferLift hc x) = algebraMap A L c * x :=
  (hc x x.property).choose_spec

/-- The series `c • F ∈ A⟦X⟧` for `F ∈ B⟦X⟧`, computed coefficientwise. -/
noncomputable def transferSeries (hc : ∀ x ∈ B, algebraMap A L c * x ∈ (algebraMap A L).range)
    (F : PowerSeries B) : A⟦X⟧ :=
  mk fun n ↦ transferLift hc (coeff n F)

variable (hc : ∀ x ∈ B, algebraMap A L c * x ∈ (algebraMap A L).range)

theorem algebraMap_coeff_transferSeries (F : PowerSeries B) (n : ℕ) :
    algebraMap A L (coeff n (transferSeries hc F)) = algebraMap A L c * ((coeff n F : B) : L) := by
  rw [transferSeries, coeff_mk, algebraMap_transferLift]

variable [FaithfulSMul A L]

/-- Extensionality for `transferSeries`: it is the unique series whose coefficients map to
`c * coeff n F`. -/
theorem transferSeries_eq_iff {F : PowerSeries B} {P : A⟦X⟧} :
    transferSeries hc F = P ↔
      ∀ n, algebraMap A L (coeff n P) = algebraMap A L c * ((coeff n F : B) : L) := by
  constructor
  · rintro rfl n
    exact algebraMap_coeff_transferSeries hc F n
  · intro h
    ext n
    apply FaithfulSMul.algebraMap_injective A L
    rw [algebraMap_coeff_transferSeries, h]

theorem transferSeries_add (F G : PowerSeries B) :
    transferSeries hc (F + G) = transferSeries hc F + transferSeries hc G := by
  rw [transferSeries_eq_iff]
  intro n
  simp [algebraMap_coeff_transferSeries, mul_add]

theorem transferSeries_zero : transferSeries hc 0 = 0 := by
  rw [transferSeries_eq_iff]
  intro n
  simp

theorem transferSeries_one : transferSeries hc 1 = C c := by
  rw [transferSeries_eq_iff]
  intro n
  rw [coeff_one, coeff_C]
  split_ifs <;> simp

theorem transferSeries_C (x : B) : transferSeries hc (C x) = C (transferLift hc x) := by
  rw [transferSeries_eq_iff]
  intro n
  rw [coeff_C, coeff_C]
  split_ifs
  · exact algebraMap_transferLift hc x
  · simp

theorem transferSeries_mul (F G : PowerSeries B) :
    C c * transferSeries hc (F * G) = transferSeries hc F * transferSeries hc G := by
  ext n
  apply FaithfulSMul.algebraMap_injective A L
  rw [coeff_C_mul, map_mul, algebraMap_coeff_transferSeries, coeff_mul, coeff_mul, map_sum]
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, map_mul,
    algebraMap_coeff_transferSeries, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

end Lift

theorem algebraMap_ne_zero_of_faithfulSMul [FaithfulSMul A L] {c : A} (hc0 : c ≠ 0) :
    algebraMap A L c ≠ 0 :=
  (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A L)).mpr hc0

namespace IsFiltComplete

variable [FaithfulSMul A L]

variable {I : Ideal A} {K : ℕ → Ideal A} (hK : IsFiltComplete I K) {a : A}
  (ha : ∀ n, a ^ n ∈ K n) {B : Subalgebra A L} {c : A} (hc0 : c ≠ 0)
  (hc : ∀ x ∈ B, algebraMap A L c * x ∈ (algebraMap A L).range)

/-- The un-bundled transfer map `F ↦ c⁻¹ · evalK (c F)`. -/
noncomputable def transferFun (F : PowerSeries B) : L :=
  algebraMap A L (hK.evalK ha (transferSeries hc F)) / algebraMap A L c

include hc0 in
theorem algebraMap_mul_transferFun (F : PowerSeries B) :
    algebraMap A L c * hK.transferFun ha hc F =
      algebraMap A L (hK.evalK ha (transferSeries hc F)) :=
  mul_div_cancel₀ _ (algebraMap_ne_zero_of_faithfulSMul hc0)

/-- **Transfer map (T1).** For a subalgebra `B ⊆ L` with `c B ⊆ A`, `c ≠ 0`, and `a` with
`aⁿ ∈ K n`, the ring hom `B⟦X⟧ →+* L`, `F ↦ c⁻¹ · evalK_a (c F)`. -/
noncomputable def transfer : PowerSeries B →+* L where
  toFun := hK.transferFun ha hc
  map_one' := by
    rw [transferFun, transferSeries_one, evalK_C]
    exact div_self (algebraMap_ne_zero_of_faithfulSMul hc0)
  map_mul' F G := by
    have hc' := algebraMap_ne_zero_of_faithfulSMul (L := L) hc0
    refine mul_left_cancel₀ (mul_ne_zero hc' hc') ?_
    calc algebraMap A L c * algebraMap A L c * hK.transferFun ha hc (F * G)
        = algebraMap A L (hK.evalK ha (C c * transferSeries hc (F * G))) := by
          rw [mul_assoc, algebraMap_mul_transferFun hK ha hc0, map_mul, evalK_C, map_mul]
      _ = algebraMap A L c * hK.transferFun ha hc F *
            (algebraMap A L c * hK.transferFun ha hc G) := by
          rw [transferSeries_mul, map_mul, map_mul, algebraMap_mul_transferFun hK ha hc0,
            algebraMap_mul_transferFun hK ha hc0]
      _ = _ := by ring
  map_zero' := by simp [transferFun, transferSeries_zero]
  map_add' F G := by
    simp only [transferFun, transferSeries_add, map_add, add_div]

theorem transfer_apply (F : PowerSeries B) :
    hK.transfer ha hc0 hc F =
      algebraMap A L (hK.evalK ha (transferSeries hc F)) / algebraMap A L c := rfl

/-- `c · transfer F = evalK (c F)`. -/
theorem algebraMap_mul_transfer (F : PowerSeries B) :
    algebraMap A L c * hK.transfer ha hc0 hc F =
      algebraMap A L (hK.evalK ha (transferSeries hc F)) :=
  hK.algebraMap_mul_transferFun ha hc0 hc F

/-- `c · transfer F ∈ A`. -/
theorem algebraMap_mul_transfer_mem_range (F : PowerSeries B) :
    algebraMap A L c * hK.transfer ha hc0 hc F ∈ (algebraMap A L).range :=
  ⟨_, (hK.algebraMap_mul_transfer ha hc0 hc F).symm⟩

/-- On constants, the transfer map is the inclusion `B ⊆ L`. -/
@[simp] theorem transfer_C (x : B) : hK.transfer ha hc0 hc (C x) = x := by
  rw [transfer_apply, transferSeries_C, evalK_C, algebraMap_transferLift,
    mul_div_cancel_left₀ _ (algebraMap_ne_zero_of_faithfulSMul hc0)]

@[simp] theorem transfer_algebraMap (r : A) :
    hK.transfer ha hc0 hc (C (algebraMap A B r)) = algebraMap A L r := by
  rw [transfer_C]
  rfl

/-- The transfer map sends `X ↦ a`. -/
@[simp] theorem transfer_X : hK.transfer ha hc0 hc X = algebraMap A L a := by
  have hc' := algebraMap_ne_zero_of_faithfulSMul (L := L) hc0
  refine mul_left_cancel₀ hc' ?_
  rw [algebraMap_mul_transfer]
  have : transferSeries hc (X : PowerSeries B) = C c * X := by
    rw [transferSeries_eq_iff]
    intro n
    rw [coeff_C_mul, coeff_X, coeff_X]
    split_ifs <;> simp
  rw [this, map_mul, evalK_C, evalK_X, map_mul]

theorem transfer_X_pow_mul (k : ℕ) (F : PowerSeries B) :
    hK.transfer ha hc0 hc (X ^ k * F) = algebraMap A L a ^ k * hK.transfer ha hc0 hc F := by
  rw [map_mul, map_pow, transfer_X]

end IsFiltComplete

end DartLean
