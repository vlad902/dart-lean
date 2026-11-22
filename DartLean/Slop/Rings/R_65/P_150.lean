module

public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.Rings.R_65.Def

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000065 = ℚ[x, y]_{(x,y)}/(x² − y³)` is not Henselian (`PROP_000150`)

`R_65` is the localization of `R_89 = ℚ[t², t³] ⊆ ℚ[t]` at the cusp (`x = t³`, `y = t²`).  The
monic `f = T² + T − x` has the simple residual root `0` (`f(0) = −x ∈ 𝔪`, `f'(0) = 1`).  A root
`s/u` in `R_65` (`s, u ∈ R_89`, `u(0) ≠ 0`) gives `s² + s u − t³ u² = 0` in `ℚ[t]`, i.e.
`(2s + u)² = u² (1 + 4t³)`; the left side has even degree and the right side odd degree
`2 deg u + 3`. -/

/-- **`RING_000065` is not Henselian** (`PROP_000150`). -/
@[dart_ring_property]
theorem not_P_150_R_65 : ¬ P_150 R_65 := by
  rintro ⟨_, hH⟩
  let _ : Algebra R_89 R_65 := by unfold R_65; infer_instance
  have : IsLocalization.AtPrime R_65 m_89 := by unfold R_65; infer_instance
  set x0 : R_89 := ⟨X ^ 3, X_pow_mem_R_89 (by omega)⟩
  set x : R_65 := algebraMap R_89 R_65 x0
  have hx : x ∈ IsLocalRing.maximalIdeal R_65 :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R_65 m_89 x0).mpr (by
      rw [mem_m_89]; simp [x0])
  set F : Polynomial R_65 := X ^ 2 + X - C x
  have hFm : F.Monic := by simp only [F]; monicity!
  obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian F hFm 0
    (by simpa [F] using (IsLocalRing.maximalIdeal R_65).neg_mem_iff.mpr hx) (by simp [F])
  have ha' : a ^ 2 + a - x = 0 := by simpa [F] using ha
  obtain ⟨s, t, rfl⟩ := IsLocalization.exists_mk'_eq m_89.primeCompl a
  have hspec := IsLocalization.mk'_spec R_65 s t
  have hS : s ^ 2 + s * t - x0 * t ^ 2 = 0 := by
    apply IsLocalization.injective R_65 (Ideal.primeCompl_le_nonZeroDivisors m_89)
    simp only [map_add, map_sub, map_mul, map_pow, map_zero]
    rw [← hspec]
    linear_combination (algebraMap R_89 R_65 t) ^ 2 * ha'
  have hP : ((s : ℚ[X]) * 2 + (t : ℚ[X])) ^ 2 = (t : ℚ[X]) ^ 2 * (1 + 4 * X ^ 3) := by
    have := congrArg Subtype.val hS
    simp only [Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow,
      ZeroMemClass.coe_zero, x0] at this
    linear_combination 4 * this
  have ht : (t : ℚ[X]) ≠ 0 := by
    intro h
    exact t.property (show (t : R_89) ∈ m_89 by rw [mem_m_89, h, coeff_zero])
  have hq : (1 + 4 * X ^ 3 : ℚ[X]).natDegree = 3 := by compute_degree!
  have hq0 : (1 + 4 * X ^ 3 : ℚ[X]) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hq; omega
  have hd := congrArg natDegree hP
  rw [natDegree_pow, natDegree_mul (pow_ne_zero 2 ht) hq0, natDegree_pow, hq] at hd
  omega

end DartLean
