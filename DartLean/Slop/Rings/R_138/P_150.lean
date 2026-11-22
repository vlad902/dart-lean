module

public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.Rings.R_138.Zeta
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000138` is not Henselian local (`PROP_000150`, **lacks**)

`T² - (1 + z₁)` is monic with simple root `1` modulo `𝔪`.  A root `a ∈ R_138` would map to `L_138 =
Frac S_138` and be integral over the integrally closed domain `S_138` (a polynomial ring over `ℚ`),
hence lie in `S_138`; then `g² = 1 + z₁` in `S_138`, which fails by degree parity after
specialising `z₁ ↦ T` and the other variables to `0`. -/

/-- `A = B_M → L = Frac S`, extending the inclusion `B ⊆ L`. -/
noncomputable def toL_138 : R_138 →+* L_138 :=
  IsLocalization.lift (M := M_138.primeCompl) (S := Localization.AtPrime M_138)
    (g := Bsub_138.subtype) (fun y => by
      refine isUnit_iff_ne_zero.mpr fun h => y.property ?_
      have : (y : Bsub_138) = 0 := Subtype.ext h
      rw [this]; exact M_138.zero_mem)

theorem toL_138_toA (s : S_138) : toL_138 (toA_138 s) = algebraMap S_138 L_138 s := by
  rw [toA_138_apply]
  exact IsLocalization.lift_eq _ _

/-- The specialisation `S → ℚ[T]`, `z₁ ↦ T`, all other variables `↦ 0`. -/
noncomputable def spec_138 : S_138 →ₐ[ℚ] Polynomial ℚ :=
  MvPolynomial.aeval (fun v => if v = Sum.inr 0 then Polynomial.X else 0)

theorem not_sq_one_add_za_138 (g : S_138) : g ^ 2 ≠ 1 + za_138 0 := by
  intro h
  have h1 := congrArg spec_138 h
  have hz : spec_138 (za_138 0) = Polynomial.X := by simp [spec_138, za_138]
  rw [map_pow, map_add, map_one, hz] at h1
  have h2 := congrArg Polynomial.natDegree h1
  have e : (Polynomial.X + 1 : Polynomial ℚ) = Polynomial.X + Polynomial.C 1 := by simp
  rw [Polynomial.natDegree_pow, add_comm, e, Polynomial.natDegree_X_add_C] at h2
  omega

theorem not_isSquare_one_add_z1_138 (a : R_138) : a ^ 2 ≠ 1 + toA_138 (za_138 0) := by
  intro ha
  set x : L_138 := toL_138 a with hx
  have hx2 : x ^ 2 = algebraMap S_138 L_138 (1 + za_138 0) := by
    rw [hx, ← map_pow, ha, ← toL_138_toA]; simp
  have hint : IsIntegral S_138 x := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (1 + za_138 0), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
    · simp [hx2]
  obtain ⟨g, hg⟩ := (IsIntegrallyClosed.isIntegral_iff (K := L_138)).mp hint
  refine not_sq_one_add_za_138 g (IsFractionRing.injective S_138 L_138 ?_)
  rw [map_pow, hg, hx2]

/-- `RING_000138` is not a Henselian local ring (`PROP_000150`). -/
@[dart_ring_property]
theorem not_P_150_R_138 : ¬ P_150 R_138 := by
  rintro ⟨_, h⟩
  let c : R_138 := toA_138 (za_138 0)
  let f : R_138[X] := X ^ 2 - C (1 + c)
  have hf : f.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hc : c ∈ IsLocalRing.maximalIdeal R_138 := by
    rw [← M_138_map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨0, rfl⟩)
  have h₁ : f.eval 1 ∈ IsLocalRing.maximalIdeal R_138 := by
    have : f.eval 1 = -c := by simp [f]
    rw [this]; exact Ideal.neg_mem_iff _ |>.mpr hc
  have h₂ : IsUnit (f.derivative.eval 1) := by
    have : f.derivative.eval 1 = toA_138 (MvPolynomial.C (2 : ℚ)) := by
      rw [show (2 : ℚ) = 1 + 1 by norm_num, MvPolynomial.C_add, map_add, MvPolynomial.C_1, map_one]
      simp [f]
    rw [this]
    refine IsUnit.of_mul_eq_one (toA_138 (MvPolynomial.C (1 / 2 : ℚ))) ?_
    rw [← map_mul, ← MvPolynomial.C_mul]
    norm_num
  obtain ⟨t, ht, -⟩ := HenselianLocalRing.is_henselian f hf 1 h₁ h₂
  refine not_isSquare_one_add_z1_138 t ?_
  have := ht.eq_zero
  simp only [f, eval_sub, eval_pow, eval_X, eval_C] at this
  exact sub_eq_zero.mp this

end DartLean
