module

public import DartLean.RingProperties.P_111.Def
public import DartLean.Slop.Rings.R_34.Def
public import DartLean.Slop.CommutativeAlgebra.QuadraticOrder
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

open Polynomial

namespace DartLean

theorem R_34_poly_eq : R_34_poly = X ^ 2 - X + C 5 := rfl

theorem R_34_poly_degree : R_34_poly.degree = 2 := by
  rw [Polynomial.degree_eq_natDegree R_34_poly_monic.ne_zero, R_34_poly_natDegree]
  rfl

theorem R_34_poly_ne_one : R_34_poly ≠ 1 := by
  intro h
  have hd := R_34_poly_natDegree
  rw [h] at hd
  simp at hd

/-! ### `R_34`-typed wrappers for the `AdjoinRoot` API

`R_34` is a `def` for `AdjoinRoot R_34_poly`; mixing the two spellings in one expression defeats
unification, so everything below is phrased in `R_34`. -/

/-- The image of `(1+√-19)/2` in `R_34 = ℤ[X]/(X²-X+5)`. -/
noncomputable def R_34_alpha : R_34 := AdjoinRoot.root R_34_poly

/-- The quotient map `ℤ[X] → R_34`. -/
noncomputable def R_34_mk : Polynomial ℤ →+* R_34 := AdjoinRoot.mk R_34_poly

theorem R_34_mk_C (x : ℤ) : R_34_mk (C x) = (x : R_34) := by
  change AdjoinRoot.mk R_34_poly (C x) = _
  rw [AdjoinRoot.mk_C]
  simp

theorem R_34_mk_X : R_34_mk X = R_34_alpha := AdjoinRoot.mk_X

theorem R_34_mk_surjective : Function.Surjective R_34_mk := AdjoinRoot.mk_surjective

theorem R_34_mk_eq_zero {g : Polynomial ℤ} : R_34_mk g = 0 ↔ R_34_poly ∣ g :=
  AdjoinRoot.mk_eq_zero

theorem R_34_mk_eq_mk {g h : Polynomial ℤ} : R_34_mk g = R_34_mk h ↔ R_34_poly ∣ g - h :=
  AdjoinRoot.mk_eq_mk

/-- `α = (1+√-19)/2` satisfies `α² = α - 5`. -/
theorem R_34_alpha_sq :
    R_34_alpha * R_34_alpha = ((1 : ℤ) : R_34) * R_34_alpha - ((5 : ℤ) : R_34) := by
  have h : R_34_mk R_34_poly = 0 := R_34_mk_eq_zero.mpr dvd_rfl
  rw [R_34_poly_eq] at h
  simp only [map_add, map_sub, map_pow, R_34_mk_X, R_34_mk_C] at h
  push_cast
  push_cast at h
  linear_combination h

/-- Every element of `R_34` is `p + qα` with `p, q : ℤ`. -/
theorem R_34_gen (a : R_34) : ∃ p q : ℤ, a = (p : R_34) + (q : R_34) * R_34_alpha := by
  obtain ⟨g, rfl⟩ := R_34_mk_surjective a
  have hnd : (g %ₘ R_34_poly).natDegree < R_34_poly.natDegree :=
    Polynomial.natDegree_modByMonic_lt g R_34_poly_monic R_34_poly_ne_one
  rw [R_34_poly_natDegree] at hnd
  have hform : g %ₘ R_34_poly
      = Polynomial.C ((g %ₘ R_34_poly).coeff 1) * Polynomial.X
        + Polynomial.C ((g %ₘ R_34_poly).coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
  refine ⟨(g %ₘ R_34_poly).coeff 0, (g %ₘ R_34_poly).coeff 1, ?_⟩
  have hmk : R_34_mk g = R_34_mk (g %ₘ R_34_poly) :=
    R_34_mk_eq_mk.mpr ⟨g /ₘ R_34_poly, by
      rw [Polynomial.modByMonic_eq_sub_mul_div g R_34_poly]; ring⟩
  rw [hmk]
  conv_lhs => rw [hform]
  simp only [map_add, map_mul, R_34_mk_C, R_34_mk_X]
  ring

/-- `1, α` is `ℤ`-linearly independent in `R_34`. -/
theorem R_34_indep (p q : ℤ) (h : (p : R_34) + (q : R_34) * R_34_alpha = 0) : p = 0 ∧ q = 0 := by
  have hmk : R_34_mk (Polynomial.C q * Polynomial.X + Polynomial.C p) = 0 := by
    simp only [map_add, map_mul, R_34_mk_C, R_34_mk_X]
    linear_combination h
  rw [R_34_mk_eq_zero] at hmk
  by_cases hz : Polynomial.C q * Polynomial.X + Polynomial.C p = 0
  · have hext := Finsupp.ext_iff.mp (AddMonoidAlgebra.ext_iff.mp hz)
    have h0 := hext 0
    have h1 := hext 1
    have hcp0 : (Polynomial.C p).coeff 0 = p := Polynomial.coeff_C_zero
    have hcp1 : (Polynomial.C p).coeff 1 = 0 := by rw [Polynomial.coeff_C]; norm_num
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
      Polynomial.coeff_X_one, Polynomial.coeff_zero, hcp0, hcp1, mul_zero, mul_one,
      zero_add, add_zero] at h0 h1
    exact ⟨h0, h1⟩
  · exfalso
    have hdle := Polynomial.degree_le_of_dvd hmk hz
    have hb : (Polynomial.C q * Polynomial.X + Polynomial.C p).degree ≤ 1 :=
      Polynomial.degree_linear_le
    rw [R_34_poly_degree] at hdle
    exact absurd (le_trans hdle hb) (by decide)

/-- The nontrivial ring endomorphism `α ↦ 1 - α` of `R_34` (the conjugation of `ℚ(√-19)`). -/
noncomputable def R_34_conj : R_34 →+* R_34 :=
  AdjoinRoot.lift (Int.castRingHom R_34) (1 - R_34_alpha) (by
    have h := R_34_alpha_sq
    push_cast at h
    rw [R_34_poly_eq]
    simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    simp only [map_ofNat]
    linear_combination h)

theorem R_34_conj_alpha : R_34_conj R_34_alpha = ((1 : ℤ) : R_34) - R_34_alpha := by
  have h : R_34_conj R_34_alpha = 1 - R_34_alpha := AdjoinRoot.lift_root _
  rw [h]
  push_cast
  ring

/-- **`ℤ[(1+√-19)/2]` is the maximal order of `ℚ(√-19)`.**  The discriminant of `X² - X + 5` is
`1 - 20 = -19`, which is prime, hence squarefree, so `quadratic_arith_of_squarefree` applies. -/
theorem R_34_isIntegrallyClosed : IsIntegrallyClosed R_34 := by
  refine isIntegrallyClosed_of_quadratic (t := 1) (n := 5) R_34_alpha
    R_34_conj R_34_alpha_sq R_34_conj_alpha R_34_gen R_34_indep ?_
  refine quadratic_arith_of_squarefree ?_
  have hp : Prime ((1 : ℤ) ^ 2 - 4 * 5) := by
    have he : ((1 : ℤ) ^ 2 - 4 * 5) = -19 := by norm_num
    rw [he, Int.prime_iff_natAbs_prime]
    norm_num
  exact hp.squarefree

/-- **`PROP_000111` ("Dedekind domain") for `RING_000034`.**  `R_34` is a domain
(`AdjoinRoot.isDomain_of_prime`), Noetherian (a quotient of `ℤ[X]`) and of dimension `≤ 1`
(going up from `ℤ`); the remaining clause is `R_34_isIntegrallyClosed`. -/
@[dart_ring_property]
theorem P_111_R_34 : P_111 R_34 := by
  dsimp [P_111]
  refine ⟨⟨⟨mul_comm⟩⟩, ?_⟩
  have hic := R_34_isIntegrallyClosed
  exact (isDedekindDomain_iff R_34 (FractionRing R_34)).mpr
    ⟨inferInstance, inferInstance, inferInstance,
      fun {_} hx ↦ (isIntegrallyClosed_iff (FractionRing R_34)).mp hic hx⟩

end DartLean
