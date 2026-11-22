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

theorem eR_mul_eR : eR * eR = eR := by
  rw [eR, e195_mul, R_195.e195_inj_iff_basics]; simp
theorem eR_mul_u2R : eR * u2R = u2R := by
  rw [eR, u2R, e195_mul, R_195.e195_inj_iff_basics]; simp
theorem eR_mul_u3R : eR * u3R = u3R := by
  rw [eR, u3R, e195_mul, R_195.e195_inj_iff_basics]; simp
theorem eR_mul_u4R : eR * u4R = u4R := by
  rw [eR, u4R, e195_mul, R_195.e195_inj_iff_basics]; simp
theorem u2R_mul_eR : u2R * eR = 0 := by
  rw [eR, u2R, e195_mul, e195_zero, R_195.e195_inj_iff_basics]; simp
theorem u3R_mul_eR : u3R * eR = 0 := by
  rw [eR, u3R, e195_mul, e195_zero, R_195.e195_inj_iff_basics]; simp
theorem u4R_mul_eR : u4R * eR = 0 := by
  rw [eR, u4R, e195_mul, e195_zero, R_195.e195_inj_iff_basics]; simp

theorem uR_mul_uR (x y : ↥S_195) (hx : x = u2R ∨ x = u3R ∨ x = u4R)
    (hy : y = u2R ∨ y = u3R ∨ y = u4R) : x * y = 0 := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    (simp only [u2R, u3R, u4R]; rw [e195_mul, e195_zero, R_195.e195_inj_iff_basics]; simp)

/-- The strictly-upper part `E₁₂ t + E₁₃ t² + E₁₄ t³`. -/
noncomputable def SR : (↥S_195)[X] := monomial 1 u2R + monomial 2 u3R + monomial 3 u4R

theorem C_eR_mul_SR : C eR * SR = SR := by
  rw [SR, mul_add, mul_add, C_mul_monomial, C_mul_monomial, C_mul_monomial, eR_mul_u2R,
    eR_mul_u3R, eR_mul_u4R]

theorem SR_mul_C_eR : SR * C eR = 0 := by
  rw [SR, add_mul, add_mul, monomial_mul_C, monomial_mul_C, monomial_mul_C, u2R_mul_eR,
    u3R_mul_eR, u4R_mul_eR]
  simp

theorem SR_mul_SR : SR * SR = 0 := by
  have h : ∀ (n m : ℕ) (x y : ↥S_195), (x = u2R ∨ x = u3R ∨ x = u4R) →
      (y = u2R ∨ y = u3R ∨ y = u4R) → monomial n x * monomial m y = 0 := by
    intro n m x y hx hy
    rw [monomial_mul_monomial, uR_mul_uR x y hx hy]; simp
  rw [SR]
  simp only [add_mul, mul_add]
  rw [h 1 1 _ _ (Or.inl rfl) (Or.inl rfl), h 1 2 _ _ (Or.inl rfl) (Or.inr (Or.inl rfl)),
    h 1 3 _ _ (Or.inl rfl) (Or.inr (Or.inr rfl)), h 2 1 _ _ (Or.inr (Or.inl rfl)) (Or.inl rfl),
    h 2 2 _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)),
    h 2 3 _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)),
    h 3 1 _ _ (Or.inr (Or.inr rfl)) (Or.inl rfl),
    h 3 2 _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)),
    h 3 3 _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))]
  simp

theorem eR_ne_zero : eR ≠ 0 := by
  rw [eR, e195_zero]; intro h; have := (R_195.e195_inj_iff_basics.mp h).1; simp at this

theorem one_sub_eR_ne_zero : 1 - eR ≠ 0 := by
  rw [sub_ne_zero, eR, e195_one]; intro h; have := (R_195.e195_inj_iff_basics.mp h).2.2.2.2.1; simp at this

/-- A right annihilator of `E₁₁, E₁₂, E₁₃, E₁₄` (all four rows) is zero. -/
theorem eq_zero_of_rows {r : ↥S_195} (h0 : eR * r = 0) (h2 : u2R * r = 0) (h3 : u3R * r = 0)
    (h4 : u4R * r = 0) : r = 0 := by
  obtain ⟨a, b, c, d, u, v, w, z, rfl⟩ := e195_surjective r
  rw [eR, e195_mul, e195_zero, R_195.e195_inj_iff_basics] at h0
  rw [u2R, e195_mul, e195_zero, R_195.e195_inj_iff_basics] at h2
  rw [u3R, e195_mul, e195_zero, R_195.e195_inj_iff_basics] at h3
  rw [u4R, e195_mul, e195_zero, R_195.e195_inj_iff_basics] at h4
  rw [e195_zero, R_195.e195_inj_iff_basics]
  simp at h0 h2 h3 h4
  simp [h0, h2, h3, h4]

end R_195

/-- `RING_000195` is **not** right McCoy (`PROP_000156`): with `e = E₁₁`, `u_k = E₁ₖ`
(`k = 2,3,4`), `f = e + Σ u_k t^{k-1}` and `g = (1 - e) - Σ u_k t^{k-1}` satisfy `f g = 0`
(`u_k u_l = 0`, `e u_k = u_k`, `u_k e = 0`), while `f r = 0` forces `E₁ₖ r = 0` for `k = 1..4`,
i.e. all four rows of `r` vanish. -/
@[dart_ring_property]
theorem not_P_156_right_R_195 : ¬ P_156.right R_195 := by
  intro h
  open Polynomial in
  have hE : (C R_195.eR) * (C R_195.eR) = C R_195.eR := by rw [← map_mul, R_195.eR_mul_eR]
  have hfg := R_195.peirce_mul_eq_zero (C R_195.eR) R_195.SR hE R_195.C_eR_mul_SR
    R_195.SR_mul_C_eR R_195.SR_mul_SR
  have hcoef0 : (C R_195.eR + R_195.SR).coeff 0 = R_195.eR := by
    simp [R_195.SR, coeff_monomial]
  have hcoef0' : (1 - C R_195.eR - R_195.SR).coeff 0 = 1 - R_195.eR := by
    simp [R_195.SR, coeff_monomial]
  have hf0 : C R_195.eR + R_195.SR ≠ 0 := by
    intro hf
    have := congrArg (fun p => p.coeff 0) hf
    simp only [hcoef0, coeff_zero] at this
    exact R_195.eR_ne_zero this
  have hg0 : 1 - C R_195.eR - R_195.SR ≠ 0 := by
    intro hg
    have := congrArg (fun p => p.coeff 0) hg
    simp only [hcoef0', coeff_zero] at this
    exact R_195.one_sub_eR_ne_zero this
  have hFG : Polynomial.opRingEquiv (↥S_195) (MulOpposite.op (1 - C R_195.eR - R_195.SR)) *
      Polynomial.opRingEquiv (↥S_195) (MulOpposite.op (C R_195.eR + R_195.SR)) = 0 := by
    rw [← map_mul, ← MulOpposite.op_mul, hfg, MulOpposite.op_zero, map_zero]
  have hne : ∀ x : (↥S_195)[X], x ≠ 0 → Polynomial.opRingEquiv (↥S_195) (MulOpposite.op x) ≠ 0 := by
    intro x hx h0
    apply hx
    have := (Polynomial.opRingEquiv (↥S_195)).injective (h0.trans (map_zero _).symm)
    simpa using this
  have hh := h _ _ (hne _ hg0) (hne _ hf0) hFG
  obtain ⟨r, hr, hrG⟩ : ∃ r : (↥S_195)ᵐᵒᵖ, r ≠ 0 ∧ C r *
      Polynomial.opRingEquiv (↥S_195) (MulOpposite.op (C R_195.eR + R_195.SR)) = 0 := hh
  have key : ∀ n, (C R_195.eR + R_195.SR).coeff n * MulOpposite.unop r = 0 := by
    intro n
    have := congrArg (fun p => p.coeff n) hrG
    simp only [coeff_C_mul, Polynomial.coeff_opRingEquiv, coeff_zero] at this
    have := congrArg MulOpposite.unop this
    simpa using this
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  have k3 := key 3
  simp only [coeff_add, coeff_C_zero, R_195.SR, coeff_monomial, Finsupp.single_apply, coeff_C_succ] at k0 k1 k2 k3
  simp only [one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero, add_zero, OfNat.ofNat_ne_one, zero_add,
    OfNat.one_ne_ofNat, Nat.succ_ne_self, Nat.reduceEqDiff] at k0 k1 k2 k3
  exact hr (MulOpposite.unop_injective (R_195.eq_zero_of_rows k0 k1 k2 k3))

end DartLean
