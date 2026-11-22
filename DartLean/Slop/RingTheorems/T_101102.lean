module

public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Injectivity.PInjective

public import DartLean.Slop.RingTheorems.T_100262

@[expose] public section

universe u

namespace DartLean

/-! # `T_101102` — left principally injective ∧ left McCoy ∧ left nonsingular ⟹ reduced

**Proof.**  Let `a² = 0`, `a ≠ 0`.
1. *Nonsingular (L).*  `l(a)` is not essential, so there is `u ≠ 0` with `Ru ∩ l(a) = 0`.
2. *P-injective (L).*  `x (u a) = 0 ⟹ x u ∈ Ru ∩ l(a) ⟹ x u = 0`, i.e. `l(ua) ⊆ l(u)`, so the map
   `R(ua) → R`, `r u a ↦ r u` is well defined and is right multiplication by some `t`:
   `u = u a t`.
3. *McCoy (L).*  `f = −ua + u x`, `g = a + (1 − at) x` satisfy `fg = 0` (coefficients `−u a²`,
   `−ua(1 − at) + ua = u a·a t`, `u(1 − at)`, all zero), `f ≠ 0` (`u ≠ 0`), `g ≠ 0` (`a ≠ 0`).  If
   `r g = 0` then `r a = 0` and `r = r a t = 0`; this contradicts left McCoy.
So `R` has no nonzero square-zero element, hence is reduced.

Step 3 is an instance, at `s = u`, `y = at`, of a general consequence of left McCoy (not stated
separately here): if `a² = 0 ≠ a`, `y ∈ r(l(a))` and `s = s y`, then `s = 0` (use the pair
`f = −sa + s x`, `g = a + (1 − y) x`).  That consequence generalizes "von Neumann regular ∧ left
McCoy ⟹ reduced" (attributed by J. Baeck, N. K. Kim, Y. Lee, P. P. Nielsen, *Zero-divisor
placement, a condition of Camillo, and the McCoy property*, to T. K. Kwak, Y. Lee, *Rings over
which coefficients of nilpotent polynomials are nilpotent*, Thm 20).  No published source is known; the proof is this project's.
-/

namespace PInjMcCoyReduced

open Polynomial

variable {R : Type u} [Ring R]

theorem coeff_linear_zero (p q : R) : (C p + C q * X).coeff 0 = p := by
  simp [coeff_C]

theorem coeff_linear_one (p q : R) : (C p + C q * X).coeff 1 = q := by
  simp [coeff_C]

/-- **Left-handed core.**  A left principally injective, left McCoy, left nonsingular ring has no
nonzero square-zero element. -/
theorem eq_zero_of_mul_self_eq_zero (hpi : P_95.left R) (hmc : P_156.left R)
    (hns : P_73.left R) {a : R} (ha : a * a = 0) : a = 0 := by
  by_contra ha0
  -- Step 1: `u ≠ 0` with `Ru ∩ l(a) = 0`.
  have hne : ¬ IsEssential (leftAnnihilator ({a} : Set R)) := fun h => ha0 (hns a h)
  obtain ⟨K, hK, hKa⟩ : ∃ K : Submodule R R, K ≠ ⊥ ∧ leftAnnihilator {a} ⊓ K = ⊥ := by
    by_contra hcon
    push Not at hcon
    exact hne hcon
  obtain ⟨u, huK, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  -- Step 2: `u = u a t`.
  have hl : ∀ x : R, x * (u * a) = 0 → x * u = 0 := by
    intro x hx
    have h1 : x * u ∈ leftAnnihilator ({a} : Set R) ⊓ K :=
      ⟨by simpa [mul_assoc] using hx, K.smul_mem x huK⟩
    rw [hKa] at h1
    exact h1
  obtain ⟨t, ht⟩ := (P_95_iff R).mp hpi (u * a) u hl
  -- Step 3: the McCoy pair.
  have hf0 : C (-(u * a)) + C u * X ≠ 0 := fun h => hu0 (by
    simpa [coeff_linear_one] using congrArg (·.coeff 1) h)
  have hg0 : C a + C (1 - a * t) * X ≠ 0 := fun h => ha0 (by
    simpa [coeff_linear_zero] using congrArg (·.coeff 0) h)
  have hfg : (C (-(u * a)) + C u * X) * (C a + C (1 - a * t) * X) = 0 := by
    rw [DartLean.T100262.linear_mul_linear]
    have e1 : -(u * a) * a = 0 := by rw [neg_mul, mul_assoc, ha, mul_zero, neg_zero]
    have e2 : -(u * a) * (1 - a * t) + u * a = 0 := by
      have : -(u * a) * (1 - a * t) + u * a = u * (a * a) * t := by noncomm_ring
      rw [this, ha, mul_zero, zero_mul]
    have e3 : u * (1 - a * t) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← ht, sub_self]
    rw [e1, e2, e3]
    simp
  obtain ⟨r, hr0, hrg⟩ := hmc _ _ hf0 hg0 hfg
  have hrg' : C r * (C a + C (1 - a * t) * X) = C (r * a) + C (r * (1 - a * t)) * X := by
    rw [mul_add, ← mul_assoc, ← C_mul, ← C_mul]
  rw [hrg'] at hrg
  have hra : r * a = 0 := by simpa [coeff_linear_zero] using congrArg (·.coeff 0) hrg
  have hr1 : r * (1 - a * t) = 0 := by simpa [coeff_linear_one] using congrArg (·.coeff 1) hrg
  apply hr0
  rw [mul_sub, mul_one, ← mul_assoc, hra, zero_mul, sub_zero] at hr1
  exact hr1

/-- Left-handed form of **T_101102**. -/
theorem isReduced (hpi : P_95.left R) (hmc : P_156.left R) (hns : P_73.left R) :
    IsReduced R :=
  (isReduced_iff_pow_one_lt 2 one_lt_two).mpr fun _ hx =>
    eq_zero_of_mul_self_eq_zero hpi hmc hns (by rwa [pow_two] at hx)

end PInjMcCoyReduced

variable {R : Type u} [Ring R]

/-- **`T_101102`**: `PROP_000095 (left) ∧ PROP_000156 (left) ∧ PROP_000073 (left) ⟹
PROP_000010`. -/
@[dart_ring_theorem]
theorem T_101102 : P_95.left R ∧ P_156.left R ∧ P_73.left R → P_10 R :=
  fun ⟨hpi, hmc, hns⟩ => PInjMcCoyReduced.isReduced hpi hmc hns

/-- The mirror (T_101103): `PROP_000095 (right) ∧ PROP_000156 (right) ∧ PROP_000073 (right) ⟹
PROP_000010`, by `T_101102` on `Rᵐᵒᵖ`. -/
theorem T_101102_right : P_95.right R ∧ P_156.right R ∧ P_73.right R → P_10 R :=
  fun h =>
    P_10.well_defined (RingEquiv.opOp R).symm (P_10.symmetric (T_101102 (R := Rᵐᵒᵖ) h))

end DartLean
