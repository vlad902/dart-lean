module

public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.Rings.R_214.Points
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

open Polynomial

namespace DartLean

universe u

/-! # `RING_000214` is not Henselian (`PROP_000150`)

`f = T² + T − x₁` is monic, `f(0) = −x₁ ∈ 𝔪` and `f'(0) = 1`.  A root `r ∈ R_214` would map under
`θ ⊤ : R_214 → K(t)` (`x_n ↦ t`) to a root of `T² + T − t`, which by the integral root theorem lies
in `K[t]`; but `p² + p` has even degree for every `p ∈ K[t]`, while `t` has degree `1`. -/

namespace R_214

/-- No `p ∈ K[t]` has `p² + p = t`. -/
theorem sq_add_self_ne_X {K : Type*} [Field K] (p : K[X]) : p ^ 2 + p ≠ X := by
  intro h
  have hp1 : p * (p + 1) = X := by rw [← h]; ring
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp1; exact X_ne_zero hp1.symm
  have hp1' : p + 1 ≠ 0 := by
    intro h1
    rw [h1, mul_zero] at hp1
    exact X_ne_zero hp1.symm
  have hdeg := congrArg natDegree hp1
  rw [natDegree_mul hp0 hp1', natDegree_X] at hdeg
  by_cases hd : p.natDegree = 0
  · rw [hd] at hdeg
    have : (p + 1).natDegree = 0 := by
      rw [eq_C_of_natDegree_eq_zero hd, ← C_1, ← C_add, natDegree_C]
    omega
  · have : (p + 1).natDegree = p.natDegree := by
      rw [← C_1, natDegree_add_C]
    omega

end R_214

/-- **`RING_000214` is not Henselian** (`PROP_000150`). -/
@[dart_ring_property]
theorem not_P_150_R_214 (prm : R_214.Param.{u}) : ¬ P_150 (R_214 prm) := by
  rintro ⟨_, hH⟩
  set x : R_214 prm := algebraMap (R_214Base prm) (R_214 prm) (x_214 prm 1)
  set F : Polynomial (R_214 prm) := X ^ 2 + (X - C x)
  have hFm : F.Monic := by
    simp only [F]
    monicity!
  have hx : x ∈ IsLocalRing.maximalIdeal (R_214 prm) := by
    have hm : x_214 prm 1 ∈ m_214 prm := Ideal.subset_span ⟨1, rfl⟩
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (R_214 prm) (m_214 prm) _).mpr hm
  obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian F hFm 0
    (by simpa [F] using (IsLocalRing.maximalIdeal (R_214 prm)).neg_mem hx)
    (by simp [F])
  have ha' : a ^ 2 + (a - x) = 0 := by simpa [F] using ha
  set L := FractionRing (Polynomial prm.K)
  set b := R_214.θ prm ⊤ a
  have hb : b ^ 2 + (b - algebraMap (Polynomial prm.K) L X) = 0 := by
    have h := congrArg (R_214.θ prm ⊤) ha'
    rw [map_add, map_sub, map_pow, map_zero, R_214.θ_algebraMap, R_214.ρ_x] at h
    simpa [R_214.pt] using h
  set G : Polynomial (Polynomial prm.K) := X ^ 2 + (X - C X)
  have hGm : G.Monic := by
    simp only [G]
    monicity!
  have hroot : aeval b G = 0 := by simpa [G] using hb
  obtain ⟨p, hp⟩ := isInteger_of_is_root_of_monic hGm hroot
  apply R_214.sq_add_self_ne_X p
  apply IsFractionRing.injective (Polynomial prm.K) L
  rw [map_add, map_pow, hp]
  linear_combination hb

end DartLean
