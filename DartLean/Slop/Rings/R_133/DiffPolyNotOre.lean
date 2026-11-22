module

public import DartLean.Slop.Rings.R_133.DiffPolyPurelyInfinite
public import DartLean.Slop.Rings.R_133.ShiftObstruction
public import DartLean.Slop.RingProperties.P_94.Def

@[expose] public section

namespace DartLean

universe u

/-! # `R_133[y; D]` (coefficientwise derivation) is not right Ore

`a = 1 - x x*` and `s = 1 + x` are killed by `D`, so they commute with `y` and act coefficientwise
on `R = k[y; D]` from either side.  Hence `s` stays regular in `R`, and `a t = s b` gives
`a tᵢ = s bᵢ` in `k = R_133` for every coefficient, so `a tᵢ = 0` by the shift obstruction
(`R_133.idem_mul_eq_zero_of_eq_one_add_gE_mul`), i.e. `a t = 0`; for `t` regular this forces
`a = 0`, which is false.  So the right Ore condition fails for `(a, s)`. -/

namespace R_133

variable {prm : R_133.Param.{u}} (δ : RingDerivation prm.K)

/-- Right multiplication by a constant killed by `D` is coefficientwise. -/
theorem coeff_mul_C_of_deriv_eq_zero {m : R_133 prm} (hm : coeffDeriv δ m = 0)
    (f : DiffPoly (coeffDeriv (prm := prm) δ)) (i : ℕ) :
    DiffPoly.coeff (coeffDeriv (prm := prm) δ) (f * DiffPoly.C (coeffDeriv (prm := prm) δ) m) i =
      DiffPoly.coeff (coeffDeriv (prm := prm) δ) f i * m := by
  classical
  by_cases hf : f = 0
  · subst hf
    rw [zero_mul]
    change (0 : R_133 prm) = 0 * m
    rw [zero_mul]
  obtain ⟨N, hN, -⟩ := DiffPoly.exists_degLe_coeff_ne_zero hf
  conv_lhs => rw [DiffPoly.eq_sum_range_of_degLe hN]
  rw [Finset.sum_mul, DiffPoly.coeff_sum]
  have hterm : ∀ j, DiffPoly.C (coeffDeriv (prm := prm) δ) (DiffPoly.coeff _ f j) *
      DiffPoly.X (coeffDeriv (prm := prm) δ) ^ j * DiffPoly.C (coeffDeriv (prm := prm) δ) m =
      DiffPoly.monomial (coeffDeriv (prm := prm) δ) j (DiffPoly.coeff _ f j * m) := fun j => by
    rw [DiffPoly.monomial_eq, mul_assoc, ((commute_C_X δ hm).pow_right j).eq.symm, ← mul_assoc,
      ← map_mul]
  simp_rw [hterm, DiffPoly.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    have h0 : DiffPoly.coeff (coeffDeriv (prm := prm) δ) f i = 0 := hN i (by omega)
    rw [h0, zero_mul]

/-- Left multiplication by a constant is coefficientwise (any constant). -/
theorem coeff_C_mul' (m : R_133 prm) (f : DiffPoly (coeffDeriv (prm := prm) δ)) (i : ℕ) :
    DiffPoly.coeff (coeffDeriv (prm := prm) δ) (DiffPoly.C (coeffDeriv (prm := prm) δ) m * f) i =
      m * DiffPoly.coeff (coeffDeriv (prm := prm) δ) f i :=
  DiffPoly.coeff_C_mul m f i

theorem coeffDeriv_one_add_gE (x : prm.X) : coeffDeriv δ (1 + gE prm x) = 0 := by
  rw [RingDerivation.map_add, RingDerivation.map_one, coeffDeriv_gE, add_zero]

theorem diffPoly_ext {f g : DiffPoly (coeffDeriv (prm := prm) δ)}
    (h : ∀ i, DiffPoly.coeff (coeffDeriv (prm := prm) δ) f i =
      DiffPoly.coeff (coeffDeriv (prm := prm) δ) g i) : f = g :=
  Finsupp.ext h

/-- `1 + x` stays regular in `R_133[y; D]`. -/
theorem C_one_add_gE_mem_nonZeroDivisors (x : prm.X) :
    DiffPoly.C (coeffDeriv (prm := prm) δ) (1 + gE prm x) ∈
      nonZeroDivisors (DiffPoly (coeffDeriv (prm := prm) δ)) := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun f hf => diffPoly_ext δ fun i => ?_, fun f hf => diffPoly_ext δ fun i => ?_⟩
  · have := congrArg (fun g => DiffPoly.coeff (coeffDeriv (prm := prm) δ) g i) hf
    simp only [coeff_C_mul'] at this
    exact eq_zero_of_one_add_gE_mul_eq_zero prm x this
  · have := congrArg (fun g => DiffPoly.coeff (coeffDeriv (prm := prm) δ) g i) hf
    simp only [coeff_mul_C_of_deriv_eq_zero δ (coeffDeriv_one_add_gE δ x)] at this
    exact eq_zero_of_mul_one_add_gE_eq_zero prm x this

/-- **The right Ore condition fails** for `a = 1 - x x*`, `s = 1 + x`. -/
theorem C_idem_mul_ne (x : prm.X) {t b : DiffPoly (coeffDeriv (prm := prm) δ)}
    (ht : t ∈ nonZeroDivisors (DiffPoly (coeffDeriv (prm := prm) δ))) :
    DiffPoly.C (coeffDeriv (prm := prm) δ) (1 - gE prm x * gS prm x) * t ≠
      DiffPoly.C (coeffDeriv (prm := prm) δ) (1 + gE prm x) * b := by
  intro h
  have h0 : DiffPoly.C (coeffDeriv (prm := prm) δ) (1 - gE prm x * gS prm x) * t = 0 :=
    diffPoly_ext δ fun i => by
      have := congrArg (fun g => DiffPoly.coeff (coeffDeriv (prm := prm) δ) g i) h
      simp only [coeff_C_mul'] at this ⊢
      exact idem_mul_eq_zero_of_eq_one_add_gE_mul prm x this
  have := (mem_nonZeroDivisors_iff.mp ht).2 _ h0
  exact DartLean.R_133.NotOre.a_ne_zero x (DiffPoly.C_injective _ (by rw [this, map_zero]))

/-- **`R_133[y; D]` is not right Ore.** -/
theorem not_P_94_right_diffPoly : ¬ P_94.right (DiffPoly (coeffDeriv (prm := prm) δ)) := by
  rintro ⟨inst⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty prm.X)
  set R := DiffPoly (coeffDeriv (prm := prm) δ)
  have hs := C_one_add_gE_mem_nonZeroDivisors δ x
  have hsop : MulOpposite.op (DiffPoly.C (coeffDeriv (prm := prm) δ) (1 + gE prm x)) ∈
      nonZeroDivisors Rᵐᵒᵖ := by
    rw [mem_nonZeroDivisors_iff] at hs ⊢
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · exact MulOpposite.unop_injective (hs.2 z.unop (MulOpposite.op_injective hz))
    · exact MulOpposite.unop_injective (hs.1 z.unop (MulOpposite.op_injective hz))
  set s0 : nonZeroDivisors Rᵐᵒᵖ := ⟨_, hsop⟩
  set r := MulOpposite.op (DiffPoly.C (coeffDeriv (prm := prm) δ) (1 - gE prm x * gS prm x))
  have key := inst.ore_eq r s0
  have ht := (inst.oreDenom r s0).property
  have ht' : (inst.oreDenom r s0 : Rᵐᵒᵖ).unop ∈ nonZeroDivisors R := by
    rw [mem_nonZeroDivisors_iff] at ht ⊢
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · exact MulOpposite.op_injective (ht.2 (MulOpposite.op z) (MulOpposite.unop_injective hz))
    · exact MulOpposite.op_injective (ht.1 (MulOpposite.op z) (MulOpposite.unop_injective hz))
  have key' := congrArg MulOpposite.unop key
  rw [MulOpposite.unop_mul, MulOpposite.unop_mul] at key'
  exact C_idem_mul_ne δ x ht' key'

end R_133

end DartLean
