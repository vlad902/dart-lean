module

public import DartLean.RingProperties.P_111.Def
public import DartLean.Slop.Divisibility.ACCPChain
public import DartLean.Slop.RingTheorems.T_13
public import DartLean.Slop.Rings.R_117.Def
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient

@[expose] public section

namespace DartLean

/-! # `RING_000117 = ℚ[ℚ]` is **not** a Dedekind domain (`PROP_000111 = false`)

`ℚ[ℚ]` is one-dimensional, integrally closed and even *almost* Dedekind (`PROP_000153`), so the
only Dedekind axiom it can fail is **Noetherian** — and it fails it badly: it has no atoms at
all.  Writing `x^q` for the group element `q ∈ ℚ`,

  `x^{1/2ⁿ} − 1 = (x^{1/2ⁿ⁺¹} − 1)(x^{1/2ⁿ⁺¹} + 1)`

gives an infinite strictly ascending chain of principal ideals
`(x − 1) ⊊ (x^{1/2} − 1) ⊊ (x^{1/4} − 1) ⊊ ⋯`.

**Strictness without degree theory.**  The natural argument compares supports, but Mathlib's
`AddMonoidAlgebra.supDegree_mul` is unusable for a grading monoid without a bottom element (see
`DartLean/Slop/MonoidAlgebra/MonoidAlgebraExtremeSupport.lean`, which works around it with `Finset.max'`).
Instead we separate the two elements by a *character*: for each `n` the
additive character `χₙ(q) = exp(2πi·2ⁿ·q)` of `(ℚ,+)` extends to a `ℚ`-algebra map
`φₙ : ℚ[ℚ] → ℂ` with

  `φₙ(x^{1/2ⁿ} − 1) = e^{2πi} − 1 = 0`,   `φₙ(x^{1/2ⁿ⁺¹} − 1) = e^{πi} − 1 = −2 ≠ 0`,

so `x^{1/2ⁿ} − 1` cannot divide `x^{1/2ⁿ⁺¹} − 1`.

`not_wellFoundedGT_isPrincipal_of_dvd_chain` turns the chain into `¬ P_88`, and `T_13`
(`Noetherian ⟹ ACC principal`) turns that into `¬ P_64`, hence `¬ P_111`. -/

namespace R_117.Chain

open AddMonoidAlgebra Complex

/-- `x^{1/2ⁿ}`. -/
noncomputable def xr (n : ℕ) : AddMonoidAlgebra ℚ ℚ :=
  AddMonoidAlgebra.single ((1 : ℚ) / 2 ^ n) (1 : ℚ)

/-- `aₙ = x^{1/2ⁿ} − 1`. -/
noncomputable def a (n : ℕ) : AddMonoidAlgebra ℚ ℚ := xr n - 1

theorem a_eq (n : ℕ) : a n = xr n - 1 := rfl

theorem xr_succ_sq (n : ℕ) : xr (n + 1) * xr (n + 1) = xr n := by
  rw [xr, xr, AddMonoidAlgebra.single_mul_single]
  congr 1
  · field_simp
    ring
  · norm_num

theorem a_dvd (n : ℕ) : a (n + 1) ∣ a n :=
  ⟨xr (n + 1) + 1, by
    rw [a_eq, a_eq]
    have h : (xr (n + 1) - 1) * (xr (n + 1) + 1) = xr (n + 1) * xr (n + 1) - 1 := by ring
    rw [h, xr_succ_sq]⟩

/-- `χₙ(q) = exp(2πi · 2ⁿ q)`, an additive character of `ℚ`. -/
noncomputable def chi (n : ℕ) : Multiplicative ℚ →* ℂ where
  toFun q := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((2 ^ n * Multiplicative.toAdd q : ℚ)) : ℂ))
  map_one' := by simp
  map_mul' x y := by
    have : ((2 ^ n * Multiplicative.toAdd (x * y) : ℚ) : ℂ)
        = ((2 ^ n * Multiplicative.toAdd x : ℚ) : ℂ) + ((2 ^ n * Multiplicative.toAdd y : ℚ) : ℂ) := by
      have ht : Multiplicative.toAdd (x * y)
          = Multiplicative.toAdd x + Multiplicative.toAdd y := rfl
      rw [ht]
      push_cast
      ring
    simp only [this, mul_add, Complex.exp_add]

/-- `φₙ : ℚ[ℚ] →ₐ[ℚ] ℂ`. -/
noncomputable def phi (n : ℕ) : AddMonoidAlgebra ℚ ℚ →ₐ[ℚ] ℂ :=
  AddMonoidAlgebra.lift ℚ ℂ ℚ (chi n)

theorem phi_xr (n m : ℕ) :
    phi n (xr m) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((2 ^ n / 2 ^ m : ℚ)) : ℂ)) := by
  rw [show phi n = AddMonoidAlgebra.lift ℚ ℂ ℚ (chi n) from rfl, xr,
    AddMonoidAlgebra.lift_single]
  simp only [one_smul, chi, MonoidHom.coe_mk, OneHom.coe_mk]
  congr 2
  rw [show Multiplicative.toAdd (Multiplicative.ofAdd ((1:ℚ) / 2 ^ m)) = (1:ℚ) / 2 ^ m from rfl]
  push_cast
  ring

theorem phi_a_self (n : ℕ) : phi n (a n) = 0 := by
  rw [a_eq, map_sub, map_one, phi_xr]
  have h : ((2 ^ n / 2 ^ n : ℚ) : ℂ) = 1 := by
    rw [div_self (by positivity)]; norm_num
  rw [h, mul_one, Complex.exp_two_pi_mul_I, sub_self]

theorem phi_a_succ (n : ℕ) : phi n (a (n + 1)) = -2 := by
  rw [a_eq, map_sub, map_one, phi_xr]
  have h : ((2 ^ n / 2 ^ (n + 1) : ℚ) : ℂ) = 1 / 2 := by
    push_cast
    rw [pow_succ]
    field_simp
  rw [h, show 2 * (Real.pi : ℂ) * Complex.I * (1 / 2) = (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_pi_mul_I]
  norm_num

theorem a_not_dvd (n : ℕ) : ¬ a n ∣ a (n + 1) := by
  rintro ⟨h, hh⟩
  have := congrArg (phi n) hh
  rw [map_mul, phi_a_self, zero_mul, phi_a_succ] at this
  norm_num at this

end R_117.Chain

open R_117.Chain in
/-- `ℚ[ℚ]` fails ACC on principal ideals: `(x−1) ⊊ (x^{1/2}−1) ⊊ (x^{1/4}−1) ⊊ ⋯`. -/
theorem R_117_not_P_88_left : ¬ P_88.left R_117 :=
  not_wellFoundedGT_isPrincipal_of_dvd_chain a a_dvd a_not_dvd

/-- `ℚ[ℚ]` is **not Noetherian**. -/
theorem R_117_not_isNoetherianRing : ¬ IsNoetherianRing R_117 := fun h =>
  R_117_not_P_88_left (T_13 (R := R_117) h)

/-- `RING_000117` (`ℚ[ℚ]`) **lacks** `PROP_000111` (Dedekind domain): it is not Noetherian. -/
@[dart_ring_property]
theorem not_P_111_R_117 : ¬ P_111 R_117 := by
  dsimp [P_111]
  rintro ⟨hc, hded⟩
  have := hc
  have := hded
  exact R_117_not_isNoetherianRing inferInstance

end DartLean
