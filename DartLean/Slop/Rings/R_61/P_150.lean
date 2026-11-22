module

public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.Rings.R_61.Def

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000061` is not Henselian local (`PROP_000150`, **lacks**)

DART's recorded reason is *"`T² − 4 + X` reduces to `T² − 4 = (T − 4)(T + 4)` which doesn't
lift"* — the factorisation printed there is wrong (`(T − 4)(T + 4) = T² − 16`); DART means
`(T − 2)(T + 2)`.  The boolean is nevertheless correct, and the same argument works with any
`c ∈ ℚˣ` in place of `4`; we use `T² − (1 + X)`, which keeps the arithmetic to a minimum.

If `R_61` were Henselian, `T² − (1 + x)` — monic, with `T = 1` a simple root modulo the maximal
ideal since its value there is `−x ∈ 𝔪` and its derivative `2` is a unit — would have a root
`a ∈ R_61`, i.e. `1 + x` would be a square.  Writing `a = g/s` with `s(0,0) ≠ 0` and clearing
denominators gives `g² = (1 + X)·s²` in `ℚ[X, Y]`; specialising `Y ↦ 0` lands in `ℚ[T]`, where
comparing degrees gives `2·deg g₀ = 1 + 2·deg s₀`, a parity contradiction.  (`s₀ ≠ 0` because its
value at `0` is `s(0, 0) ≠ 0`.)
-/

/-- The specialisation `ℚ[X, Y] → ℚ[T]`, `X ↦ T`, `Y ↦ 0`. -/
noncomputable def evY0_61 : Q2_61 →+* Polynomial ℚ :=
  (MvPolynomial.aeval (R := ℚ) ![(Polynomial.X : Polynomial ℚ), 0]).toRingHom

@[simp] theorem evY0_61_X : evY0_61 X_61 = Polynomial.X := by simp [evY0_61, X_61]

/-- Evaluating `evY0_61 p` at `0` is `p(0, 0)`: both sides are ring maps `ℚ[X, Y] → ℚ` agreeing
on constants and on the two variables. -/
theorem eval_zero_evY0_61 (p : Q2_61) :
    Polynomial.eval 0 (evY0_61 p) = MvPolynomial.eval (0 : Fin 2 → ℚ) p := by
  revert p
  suffices h : ((Polynomial.evalRingHom (0 : ℚ)).comp evY0_61)
      = MvPolynomial.eval (0 : Fin 2 → ℚ) from
    fun p ↦ congrFun (congrArg DFunLike.coe h) p
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
  · simp [evY0_61]
  · fin_cases i <;> simp [evY0_61]

/-- **`1 + x` is not a square in `R_61`.** -/
theorem not_isSquare_one_add_x_61 : ∀ a : R_61, a ^ 2 ≠ 1 + x_61 := by
  intro a ha
  obtain ⟨⟨g, s⟩, hgs⟩ := IsLocalization.mk'_surjective m_61.primeCompl a
  -- clear denominators: `g² = (1 + X)·s²` in `ℚ[X, Y]`
  have hspec : a * algebraMap Q2_61 R_61 (s : Q2_61) = algebraMap Q2_61 R_61 g := by
    rw [← hgs]; exact IsLocalization.mk'_spec R_61 g s
  have hsq : algebraMap Q2_61 R_61 ((1 + X_61) * (s : Q2_61) ^ 2)
      = algebraMap Q2_61 R_61 (g ^ 2) := by
    rw [map_mul, map_pow, map_pow, map_add, map_one]
    rw [show algebraMap Q2_61 R_61 X_61 = x_61 from rfl, ← ha]
    rw [← mul_pow, hspec]
  have hpoly : (1 + X_61) * (s : Q2_61) ^ 2 = g ^ 2 := R_61_algebraMap_injective hsq
  -- specialise `Y ↦ 0`
  have hone : evY0_61 (1 + X_61) = Polynomial.X + Polynomial.C 1 := by
    rw [map_add, map_one, evY0_61_X, add_comm]
    simp
  have hpoly' : (Polynomial.X + Polynomial.C 1) * (evY0_61 (s : Q2_61)) ^ 2
      = (evY0_61 g) ^ 2 := by
    rw [← hone, ← map_pow, ← map_mul, hpoly, map_pow]
  -- `s₀ ≠ 0` because `s ∉ 𝔪` means `s(0,0) ≠ 0`
  have hs0 : evY0_61 (s : Q2_61) ≠ 0 := by
    intro h
    have hev : MvPolynomial.eval (0 : Fin 2 → ℚ) (s : Q2_61) = 0 := by
      rw [← eval_zero_evY0_61, h, Polynomial.eval_zero]
    refine s.property ?_
    rw [SetLike.mem_coe, mem_m_61]
    exact hev
  have hXC : (Polynomial.X + Polynomial.C 1 : Polynomial ℚ) ≠ 0 := by
    intro h
    have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_X_add_C] at this
    simp at this
  have hg0 : evY0_61 g ≠ 0 := by
    intro h
    rw [h] at hpoly'
    simp only [ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true] at hpoly'
    exact (mul_ne_zero hXC (pow_ne_zero 2 hs0)) hpoly'
  -- degrees: `2·deg g₀ = 1 + 2·deg s₀`
  have hdeg := congrArg Polynomial.natDegree hpoly'
  rw [Polynomial.natDegree_mul hXC (pow_ne_zero 2 hs0), Polynomial.natDegree_X_add_C,
    Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hdeg
  omega

/-- DART records `RING_000061 × PROP_000150` ("Henselian local") as **lacks**. -/
@[dart_ring_property]
theorem not_P_150_R_61 : ¬ P_150 R_61 := by
  rintro ⟨hcomm, hhen⟩
  have hhen' : HenselianLocalRing R_61 := hhen
  set f : Polynomial R_61 := Polynomial.X ^ 2 - Polynomial.C (1 + x_61) with hf
  have hmonic : f.Monic := by
    rw [hf]
    exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hx : x_61 ∈ IsLocalRing.maximalIdeal R_61 :=
    (IsLocalRing.mem_maximalIdeal _).mpr x_61_not_isUnit
  have heval : f.eval 1 ∈ IsLocalRing.maximalIdeal R_61 := by
    have : f.eval 1 = -x_61 := by
      rw [hf]
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, one_pow]
      ring
    rw [this]
    exact Submodule.neg_mem _ hx
  have hder : IsUnit (Polynomial.derivative f |>.eval 1) := by
    have h2 : (Polynomial.derivative f).eval 1 = 2 := by
      rw [hf, Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C]
      simp
    rw [h2]
    have h4 : (2 : R_61) = algebraMap Q2_61 R_61 (2 : Q2_61) := (map_ofNat _ 2).symm
    rw [h4]
    refine (IsLocalization.AtPrime.isUnit_to_map_iff R_61 m_61 (2 : Q2_61)).mpr ?_
    intro hmem
    rw [SetLike.mem_coe, mem_m_61] at hmem
    simp only [MvPolynomial.eval_zero] at hmem
    rw [map_ofNat] at hmem
    norm_num at hmem
  obtain ⟨a, hroot, -⟩ := HenselianLocalRing.is_henselian f hmonic 1 heval hder
  refine not_isSquare_one_add_x_61 a ?_
  have : f.eval a = 0 := hroot
  rw [hf] at this
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at this
  linear_combination this

end DartLean
