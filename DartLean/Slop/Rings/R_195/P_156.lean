module

public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Rings.R_195.Basics
public import Mathlib.RingTheory.Polynomial.Opposites

@[expose] public section

namespace DartLean

namespace R_195

open Polynomial

/-- Peirce-type zero product: if `E` is idempotent and `S` satisfies `E S = S`, `S E = 0`,
`S S = 0`, then `(E + S)(1 - E - S) = 0`. -/
theorem peirce_mul_eq_zero {R : Type*} [Ring R] (E S : R) (hE : E * E = E) (h1 : E * S = S)
    (h2 : S * E = 0) (h3 : S * S = 0) : (E + S) * (1 - E - S) = 0 := by
  have : (E + S) * (1 - E - S) = E - E * E - E * S + S - S * E - S * S := by noncomm_ring
  rw [this, hE, h1, h2, h3]
  simp

/-! ### Left McCoy fails: `e = E₂₂`, `u = E₂₄` -/

/-- `E₂₂` (1-indexed). -/
def eL : ↥S_195 := e195 0 0 0 0 1 0 0 0
/-- `E₂₄` (1-indexed). -/
def uL : ↥S_195 := e195 0 0 0 0 0 1 0 0
/-- `1 - E₂₂`. -/
def emL : ↥S_195 := e195 1 0 0 0 0 0 1 1

theorem emL_eq : emL = 1 - eL := by
  rw [eq_sub_iff_add_eq, emL, eL, e195_add, e195_one, R_195.e195_inj_iff_basics]
  simp

theorem eL_mul_eL : eL * eL = eL := by
  rw [eL, e195_mul, R_195.e195_inj_iff_basics]; simp
theorem eL_mul_uL : eL * uL = uL := by
  rw [eL, uL, e195_mul, R_195.e195_inj_iff_basics]; simp
theorem uL_mul_eL : uL * eL = 0 := by
  rw [eL, uL, e195_mul, e195_zero, R_195.e195_inj_iff_basics]; simp
theorem uL_mul_uL : uL * uL = 0 := by
  rw [uL, e195_mul, e195_zero, R_195.e195_inj_iff_basics]; simp

/-- Left annihilator of `{1 - E₂₂, E₂₄}` is zero: `r (1 - E₂₂) = 0` and `r E₂₄ = 0` force `r = 0`. -/
theorem eq_zero_of_mul_emL_uL {r : ↥S_195} (h1 : r * emL = 0) (h2 : r * uL = 0) : r = 0 := by
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective r
  rw [emL, e195_mul, e195_zero, R_195.e195_inj_iff_basics] at h1
  rw [uL, e195_mul, e195_zero, R_195.e195_inj_iff_basics] at h2
  simp at h1 h2
  rw [e195_zero, R_195.e195_inj_iff_basics]
  simp [h1, h2]

theorem eL_ne_zero : eL ≠ 0 := by
  rw [eL, e195_zero]; intro h; have := (R_195.e195_inj_iff_basics.mp h).2.2.2.2.1; simp at this
theorem emL_ne_zero : emL ≠ 0 := by
  rw [emL, e195_zero]; intro h; have := (R_195.e195_inj_iff_basics.mp h).1; simp at this

end R_195

/-- `RING_000195` is **not** left McCoy (`PROP_000156`): with `e = E₂₂`, `u = E₂₄`,
`f = e + u t` and `g = (1 - e) - u t` satisfy `f g = 0`, but a left annihilator `r` of the
coefficients of `g` has `r (1 - e) = 0 = r u`, hence `r = 0` (the map `x ↦ x u` is injective
on `R e = 𝔽₂E₁₂ + 𝔽₂E₂₂`). -/
@[dart_ring_property]
theorem not_P_156_left_R_195 : ¬ P_156.left R_195 := by
  intro h
  open Polynomial in
  let S : (↥S_195)[X] := monomial 1 R_195.uL
  have hE : (C R_195.eL) * (C R_195.eL) = C R_195.eL := by rw [← map_mul, R_195.eL_mul_eL]
  have h1 : (C R_195.eL) * S = S := by
    rw [show S = monomial 1 R_195.uL from rfl, C_mul_monomial, R_195.eL_mul_uL]
  have h2 : S * (C R_195.eL) = 0 := by
    rw [show S = monomial 1 R_195.uL from rfl, monomial_mul_C, R_195.uL_mul_eL]; simp
  have h3 : S * S = 0 := by
    rw [show S = monomial 1 R_195.uL from rfl, monomial_mul_monomial, R_195.uL_mul_uL]; simp
  have hfg := R_195.peirce_mul_eq_zero _ S hE h1 h2 h3
  have hg : (1 : (↥S_195)[X]) - C R_195.eL - S = C R_195.emL - S := by
    rw [R_195.emL_eq, map_sub, map_one]
  rw [hg] at hfg
  have hf0 : C R_195.eL + S ≠ 0 := by
    intro hf
    have := congrArg (fun p => p.coeff 0) hf
    simp only [coeff_add, coeff_C_zero, coeff_monomial, Finsupp.single_apply, one_ne_zero, ↓reduceIte, add_zero, coeff_zero, S] at this
    exact R_195.eL_ne_zero this
  have hg0 : C R_195.emL - S ≠ 0 := by
    intro hg0
    have := congrArg (fun p => p.coeff 0) hg0
    simp only [coeff_sub, coeff_C_zero, coeff_monomial, Finsupp.single_apply, one_ne_zero, ↓reduceIte, sub_zero, coeff_zero, S] at this
    exact R_195.emL_ne_zero this
  obtain ⟨r, hr, hrg⟩ := h (C R_195.eL + S) (C R_195.emL - S) hf0 hg0 hfg
  apply hr
  have c0 := congrArg (fun p => p.coeff 0) hrg
  have c1 := congrArg (fun p => p.coeff 1) hrg
  simp only [coeff_C_mul, coeff_sub, coeff_C_zero, coeff_zero, S, coeff_monomial, Finsupp.single_apply] at c0 c1
  simp only [one_ne_zero, ↓reduceIte, sub_zero, coeff_C_succ, zero_sub, mul_neg, neg_eq_zero] at c0 c1
  exact R_195.eq_zero_of_mul_emL_uL c0 (by simpa using c1)

namespace R_195

open Polynomial

/-! ### Right McCoy fails: `e = E₁₁`, `u_k = E₁ₖ` -/

/-- `E₁₁` (1-indexed). -/
def eR : ↥S_195 := e195 1 0 0 0 0 0 0 0
/-- `E₁₂`. -/
def u2R : ↥S_195 := e195 0 1 0 0 0 0 0 0
/-- `E₁₃`. -/
def u3R : ↥S_195 := e195 0 0 1 0 0 0 0 0
/-- `E₁₄`. -/
def u4R : ↥S_195 := e195 0 0 0 1 0 0 0 0

/-- The strictly-upper part `E₁₂ t + E₁₃ t² + E₁₄ t³`. -/
noncomputable def SR : (↥S_195)[X] := monomial 1 u2R + monomial 2 u3R + monomial 3 u4R

end R_195

end DartLean
