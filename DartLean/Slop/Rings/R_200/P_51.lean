module

public import DartLean.Slop.Rings.R_200.P_2
public import DartLean.Slop.Rings.R_66.P_generated
public import DartLean.Slop.PI.KaplanskyFull

@[expose] public noncomputable section

/-! # `RING_000200` is not a PI ring

Makar-Limanov's skew field contains `q₁, p₁` with `q₁ p₁ − p₁ q₁ = 1` (`R_200.q₁_mul_p₁_sub`) and
has characteristic `0`, so `x ↦ q₁`, `y ↦ p₁` is a ring hom from the first Weyl algebra
`A₁(ℚ) = R_66`; `A₁(ℚ)` is simple (`R_66_isSimpleRing`), so the hom is injective, and `A₁(ℚ)` is
not PI (`not_P_51_R_66`).  PI passes to subrings. -/

namespace DartLean

/-! ### `[q₁, p₁] = 1`

`q₁ ∗ p₁ = q₁p₁ + 1` and `p₁ ∗ q₁ = p₁q₁`, so `[q₁, p₁] = 1` (Makar-Limanov p. 119, proof of
Lemma 1: `f_{q₁} = [f, p₁]`; Kolesnikov p. 381). -/

namespace R_200

open HahnSeries Finset

variable {F : Type*} [Field F]

theorem w_zero (b : Bool) : w F b 0 = wP F b 0 := w_even b 0
theorem w_one (b : Bool) : w F b 1 = wQ F b 0 := w_odd b 0

/-- `∂(g)/∂z` for a monomial of `G_{1,·}` with two generators. -/
theorem DN_two_single (b : Bool) (g : Γ) :
    DN F b 2 (single g (1 : F)) =
      single g (1 : F) * (((exps g 0 : ℚ) : F) • wP F b 0 + ((exps g 1 : ℚ) : F) • wQ F b 0) := by
  rw [DN_single]
  simp [Finset.sum_range_succ, w_zero, w_one]

theorem DN_q_q : DN F true 2 (single (gen 1) (1 : F)) = 1 := by
  rw [DN_two_single, wP_zero, wQ_zero]
  simp [gen, single_mul_single]

theorem DN_q_p : DN F true 2 (single (gen 0) (1 : F)) = 0 := by
  rw [DN_two_single, wP_zero, wQ_zero]
  simp [gen]

theorem DN_p_p : DN F false 2 (single (gen 0) (1 : F)) = 1 := by
  rw [DN_two_single, wP_zero, wQ_zero]
  simp [gen, single_mul_single]

theorem DN_pow_eq_zero_of {b : Bool} {a : F⟦Γ⟧} {i : ℕ} (hi : 2 ≤ i)
    (ha : DN F b 2 a = 0 ∨ DN F b 2 a = 1) : (DN F b 2 ^ i) a = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [pow_succ, mul_apply_eq_comp]
  rcases ha with ha | ha
  · rw [ha, map_zero]
  · rw [ha, pow_succ, mul_apply_eq_comp, DN_one, map_zero]

variable [CharZero F]

theorem twN_q_p :
    twN 1 true (single (gen 1) (1 : F)) (single (gen 0) (1 : F)) =
      single (gen 1) (1 : F) * single (gen 0) (1 : F) + 1 := by
  rw [twN, SummableFamily.hsum_eq_sum _ (range 2)]
  · simp [Finset.sum_range_succ, twFam, twTerm, DN_q_q, DN_p_p]
  · intro i hi
    simp only [Finset.mem_range, not_lt] at hi
    simp [twFam, twTerm, DN_pow_eq_zero_of hi (Or.inr DN_q_q)]

theorem twN_p_q :
    twN 1 true (single (gen 0) (1 : F)) (single (gen 1) (1 : F)) =
      single (gen 0) (1 : F) * single (gen 1) (1 : F) := by
  rw [twN, SummableFamily.hsum_eq_sum _ (range 2)]
  · simp [Finset.sum_range_succ, twFam, twTerm, DN_q_p]
  · intro i hi
    simp only [Finset.mem_range, not_lt] at hi
    simp [twFam, twTerm, DN_pow_eq_zero_of hi (Or.inl DN_q_p)]

omit [CharZero F] in
theorem gen_support_G {k : ℕ} (hk : k < 2) : (single (gen k) (1 : F)).support ⊆ G 1 1 :=
  fun g hg => by rw [supp_single g hg]; exact gen_mem_G hk

/-- The generator `p₁` of Makar-Limanov's skew field. -/
def p₁ : MLA F := ⟨single (gen 0) 1, mem_Asub_of one_ne_zero (gen_support_G (by norm_num))⟩
/-- The generator `q₁` of Makar-Limanov's skew field. -/
def q₁ : MLA F := ⟨single (gen 1) 1, mem_Asub_of one_ne_zero (gen_support_G (by norm_num))⟩

/-- `q₁ ∗ p₁ - p₁ ∗ q₁ = 1`. -/
theorem q₁_mul_p₁_sub : (q₁ : MLA F) * p₁ - p₁ * q₁ = 1 := by
  apply Subtype.ext
  simp only [AddSubgroup.coe_sub, coe_mul, coe_one, p₁, q₁]
  rw [star_eq_twN one_ne_zero (gen_support_G (by norm_num)) (gen_support_G (by norm_num)),
    star_eq_twN one_ne_zero (gen_support_G (by norm_num)) (gen_support_G (by norm_num)),
    twN_q_p, twN_p_q, mul_comm]
  abel

end R_200

namespace R_200

open HahnSeries

variable {F : Type*} [Field F] [CharZero F]

theorem coe_natCast (n : ℕ) : ((n : MLA F) : F⟦Γ⟧) = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, AddSubgroup.coe_add, ih, coe_one, Nat.cast_succ]

instance : CharZero (MLA F) where
  cast_injective m n h := by
    have h' := congrArg (fun a : MLA F => (a : F⟦Γ⟧)) h
    simp only [coe_natCast] at h'
    rw [← map_natCast (HahnSeries.C : F →+* F⟦Γ⟧), ← map_natCast (HahnSeries.C : F →+* F⟦Γ⟧)]
      at h'
    exact Nat.cast_injective (HahnSeries.C_injective h')

end R_200

open R_200

instance (prm : R_200.Param) : CharZero (R_200 prm) := inferInstanceAs (CharZero (MLA prm.F))

/-- The first Weyl algebra `A₁(ℚ)` inside Makar-Limanov's skew field: `x ↦ q₁`, `y ↦ p₁`. -/
def R_200.weylHom (prm : R_200.Param) : R_66 →+* R_200 prm :=
  (RingQuot.liftAlgHom ℚ (B := R_200 prm) ⟨FreeAlgebra.lift ℚ (A := R_200 prm) fun i : Fin 2 =>
      if i = 0 then (q₁ : R_200 prm) else (p₁ : R_200 prm), by
    rintro _ _ ⟨⟩
    simp only [R_66.X0, R_66.Y0, map_sub, map_mul, FreeAlgebra.lift_ι_apply, map_one]
    exact q₁_mul_p₁_sub (F := prm.F)⟩).toRingHom

/-- `PROP_000051` for `RING_000200`: Makar-Limanov's skew field is not a PI ring, since it
contains the first Weyl algebra `A₁(ℚ)` (`R_200.weylHom`, injective because `A₁(ℚ)` is simple). -/
@[dart_ring_property]
theorem not_P_51_R_200 (prm : R_200.Param) : ¬ P_51 (R_200 prm) := fun h =>
  have := R_66_isSimpleRing
  not_P_51_R_66 (DartLean.PICentralSimple.P_51_of_injective (R_200.weylHom prm) (R_200.weylHom prm).injective h)

end DartLean
