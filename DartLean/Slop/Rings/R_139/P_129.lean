module

public import DartLean.Slop.RingProperties.P_129.Def
public import DartLean.Slop.PowerSeries.PowerSeriesDualNumber
public import DartLean.Slop.Rings.R_139.Def

@[expose] public section

open PowerSeries RingTheory.Sequence
open scoped Pointwise

namespace DartLean

/-! # `RING_000139 = (ℤ/8)[X]/(X²)` is a local complete intersection (`PROP_000129`)

`S = ℤ₂⟦X⟧` is regular local (`ℤ₂` is a DVR), and `S ⧸ (X², 8) ≃+* (ℤ/8)[ε] = R_139` via
`f ↦ (f₀ mod 8) + (f₁ mod 8) ε`.  `[X², 8]` is an `S`-regular sequence: `X²` is a nonzerodivisor
of the domain `S`, and `8` is a nonzerodivisor on `S ⧸ (X²) = ℤ₂[ε]`, as `ℤ₂` is a domain of
characteristic `0`. -/

namespace R_139

/-- The presenting regular local ring `ℤ₂⟦X⟧`. -/
abbrev S := PowerSeries ℤ_[2]

/-- `ℤ₂⟦X⟧ → (ℤ/8)⟦X⟧ → (ℤ/8)[ε] = R_139`. -/
noncomputable def toR : S →+* DualNumber (ZMod 8) :=
  (powerSeriesToDualNumber (ZMod 8)).comp (PowerSeries.map (PadicInt.toZModPow (p := 2) 3))

theorem fst_toR (f : S) :
    (toR f).fst = PadicInt.toZModPow 3 (constantCoeff f) := by
  change (toDualNumberFun (ZMod 8) (PowerSeries.map (PadicInt.toZModPow 3) f)).fst = _
  rw [fst_toDualNumberFun, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply]

theorem snd_toR (f : S) :
    (toR f).snd = PadicInt.toZModPow 3 (coeff 1 f) := by
  change (toDualNumberFun (ZMod 8) (PowerSeries.map (PadicInt.toZModPow 3) f)).snd = _
  rw [snd_toDualNumberFun, coeff_map]

theorem toR_surjective : Function.Surjective toR := by
  intro z
  refine ⟨PowerSeries.C ((z.fst.val : ℕ) : ℤ_[2]) +
    PowerSeries.C ((z.snd.val : ℕ) : ℤ_[2]) * PowerSeries.X, ?_⟩
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [fst_toR]; simp
  · rw [snd_toR]; simp

theorem eight_eq : (8 : ℤ_[2]) = (2 : ℤ_[2]) ^ 3 := by norm_num

theorem mem_ker_toZModPow {a : ℤ_[2]} : PadicInt.toZModPow (p := 2) 3 a = 0 ↔ (8 : ℤ_[2]) ∣ a := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, eight_eq]
  norm_num

/-- The two generators `X², 8` of the kernel. -/
noncomputable def gens : List S := [PowerSeries.X ^ 2, PowerSeries.C 8]

theorem ker_toR : RingHom.ker toR = Ideal.ofList gens := by
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have h0 : PadicInt.toZModPow (p := 2) 3 (constantCoeff f) = 0 := by
      rw [← fst_toR, hf, TrivSqZeroExt.fst_zero]
    have h1 : PadicInt.toZModPow (p := 2) 3 (coeff 1 f) = 0 := by
      rw [← snd_toR, hf, TrivSqZeroExt.snd_zero]
    obtain ⟨a, ha⟩ := mem_ker_toZModPow.mp h0
    obtain ⟨b, hb⟩ := mem_ker_toZModPow.mp h1
    have hdvd : (PowerSeries.X : S) ^ 2 ∣
        f - PowerSeries.C (constantCoeff f) - PowerSeries.C (coeff 1 f) * PowerSeries.X := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      have hm2 : m = 0 ∨ m = 1 := by omega
      rcases hm2 with rfl | rfl
      · simp
      · simp
    obtain ⟨g, hg⟩ := hdvd
    have hf' : f = PowerSeries.X ^ 2 * g +
        PowerSeries.C 8 * (PowerSeries.C a + PowerSeries.C b * PowerSeries.X) := by
      rw [← hg, mul_add, ← mul_assoc, ← map_mul, ← map_mul, ← ha, ← hb]
      ring
    rw [hf', gens, Ideal.ofList_cons, Ideal.ofList_singleton]
    exact Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
      (Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  · rw [gens, Ideal.ofList_cons, Ideal.ofList_singleton, sup_le_iff,
      Ideal.span_le, Ideal.span_le]
    constructor
    · rintro _ rfl
      rw [SetLike.mem_coe, RingHom.mem_ker]
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [fst_toR]; simp
      · rw [snd_toR]; simp [PowerSeries.coeff_X_pow]
    · rintro _ rfl
      rw [SetLike.mem_coe, RingHom.mem_ker]
      have : PadicInt.toZModPow (p := 2) 3 8 = 0 := mem_ker_toZModPow.mpr dvd_rfl
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [fst_toR]; simp [this]
      · rw [snd_toR]; simp

theorem X_sq_ne_zero : (PowerSeries.X : S) ^ 2 ≠ 0 := pow_ne_zero 2 PowerSeries.X_ne_zero

theorem mem_X_sq_smul_top {f : S} :
    f ∈ ((PowerSeries.X : S) ^ 2 • ⊤ : Submodule S S) ↔
      constantCoeff f = 0 ∧ coeff 1 f = 0 := by
  have h2 : ((PowerSeries.X : S) ^ 2 • ⊤ : Submodule S S) = Ideal.span {PowerSeries.X ^ 2} := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
  rw [h2, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by norm_num), h 1 (by norm_num)⟩
  · rintro ⟨h0, h1⟩ m hm
    have hm2 : m = 0 ∨ m = 1 := by omega
    rcases hm2 with rfl | rfl
    · simpa using h0
    · exact h1

theorem isWeaklyRegular_gens : IsWeaklyRegular S gens := by
  refine IsWeaklyRegular.cons ?_ (IsWeaklyRegular.cons ?_ (IsWeaklyRegular.nil _ _))
  · exact fun a b hab => mul_left_cancel₀ X_sq_ne_zero hab
  · rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro f hf
    rw [smul_eq_mul, mem_X_sq_smul_top] at hf
    rw [mem_X_sq_smul_top]
    have h8 : (8 : ℤ_[2]) ≠ 0 := by norm_num
    simp only [map_mul, PowerSeries.constantCoeff_C, PowerSeries.coeff_C_mul] at hf
    exact ⟨(mul_eq_zero.mp hf.1).resolve_left h8, (mul_eq_zero.mp hf.2).resolve_left h8⟩

theorem ofList_ne_top : Ideal.ofList gens ≠ ⊤ := by
  have : Nontrivial (DualNumber (ZMod 8)) := inferInstanceAs (Nontrivial R_139)
  rw [← ker_toR]
  exact RingHom.ker_ne_top _

theorem isRegular_gens : IsRegular S gens := by
  refine ⟨isWeaklyRegular_gens, ?_⟩
  have h2 : (Ideal.ofList gens • ⊤ : Submodule S S) = Ideal.ofList gens := by
    ext x; simp
  rw [h2]
  exact ofList_ne_top.symm

/-- `ℤ₂⟦X⟧ ⧸ (X², 8) ≃+* R_139`. -/
noncomputable def quotEquiv : (S ⧸ Ideal.ofList gens) ≃+* DualNumber (ZMod 8) :=
  (Ideal.quotEquivOfEq ker_toR.symm).trans (RingHom.quotientKerEquivOfSurjective toR_surjective)

theorem isCompleteIntersectionLocalRing_quot :
    IsCompleteIntersectionLocalRing (S ⧸ Ideal.ofList gens) :=
  (quotient_isCompleteIntersectionLocalRing_iff S _ ofList_ne_top).mpr
    ⟨gens, rfl, isRegular_gens⟩

end R_139

/-- **`RING_000139 = (ℤ/8)[X]/(X²)` is a local complete intersection** (`PROP_000129`). -/
@[dart_ring_property]
theorem P_129_R_139 : P_129 R_139 := by
  refine ⟨CommMagma.to_isCommutative, ?_⟩
  have _ : IsNoetherianRing R_139 := isNoetherianRing_of_ringEquiv _ R_139.quotEquiv
  have _ := R_139.isCompleteIntersectionLocalRing_quot
  exact isCompleteIntersectionLocalRing_of_ringEquiv (R' := R_139) R_139.quotEquiv

end DartLean
