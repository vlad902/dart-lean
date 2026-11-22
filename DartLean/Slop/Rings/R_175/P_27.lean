module

public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.Slop.Rings.R_175.Def

@[expose] public section

/-! # `RING_000175` lacks `PROP_000027` (stable range 1)

`ℚ[T,T⁻¹]` does not have stable range 1.  Take `a = 5 − 2T` and `b = 1 − a²`, so `a·a + b = 1`.
Both `a(2) = 1` and `a(3) = −1` square to `1`, so `b(2) = b(3) = 0`; any `a + y b` thus takes the
values `1` at `T = 2` and `−1` at `T = 3`.  But the units of `ℚ[T,T⁻¹]` are the monomials `c Tⁿ`
(`R_175_isUnit_eval`), and `c·2ⁿ` and `c·3ⁿ` have the same sign. -/

open LaurentPolynomial Polynomial

namespace DartLean

/-- Evaluation of a Laurent polynomial over `ℚ` at a nonzero rational. -/
noncomputable def R_175_ev (s : ℚ) (hs : s ≠ 0) : ℚ[T;T⁻¹] →+* ℚ :=
  LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 s hs)

/-- **Units of `ℚ[T,T⁻¹]` are monomials** (read off through evaluation): a unit `u` has a
constant `c` and integers `n, i` such that `sⁿ · u(s) = c · sⁱ` for every nonzero rational `s`. -/
theorem R_175_isUnit_eval {u : ℚ[T;T⁻¹]} (hu : IsUnit u) :
    ∃ (c : ℚ) (n i : ℕ), ∀ (s : ℚ) (hs : s ≠ 0), s ^ n * R_175_ev s hs u = c * s ^ i := by
  obtain ⟨v, huv⟩ := hu.exists_right_inv
  obtain ⟨n, p, hp⟩ := exists_T_pow u
  obtain ⟨m, q, hq⟩ := exists_T_pow v
  have hpq : p * q = X ^ (n + m) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hp, hq, Polynomial.toLaurent_X_pow]
    calc u * T n * (v * T m) = (u * v) * (T n * T m) := by ring
      _ = T ((n + m : ℕ) : ℤ) := by rw [huv, one_mul, ← T_add]; push_cast; rfl
  obtain ⟨i, -, hassoc⟩ := (dvd_prime_pow Polynomial.prime_X (n + m)).mp ⟨q, hpq.symm⟩
  obtain ⟨w, hw⟩ := hassoc.symm
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp w.isUnit
  refine ⟨c, n, i, fun s hs => ?_⟩
  have h := congrArg (R_175_ev s hs) hp
  simp only [R_175_ev, eval₂_toLaurent, map_mul, eval₂_T_n] at h
  rw [← hw, ← hc, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  simp only [Units.val_mk0, RingHom.id_apply] at h
  rw [R_175_ev, mul_comm, ← h, mul_comm]

@[dart_ring_property]
theorem not_P_27_R_175 : ¬ P_27 R_175 := by
  intro h0
  have h : ∀ a b x : ℚ[T;T⁻¹], x * a + b = 1 → ∃ y : ℚ[T;T⁻¹], IsUnit (a + y * b) := h0
  set a : ℚ[T;T⁻¹] := LaurentPolynomial.C 5 - LaurentPolynomial.C 2 * T 1 with ha
  have hab : a * a + (1 - a * a) = 1 := by ring
  obtain ⟨y, hy⟩ := h a (1 - a * a) a hab
  obtain ⟨c, n, i, hc⟩ := R_175_isUnit_eval (u := a + y * (1 - a * a)) hy
  have h2 := hc 2 (by norm_num)
  have h3 := hc 3 (by norm_num)
  simp only [R_175_ev, map_add, map_mul, map_sub, map_one, ha, LaurentPolynomial.eval₂_C, eval₂_T,
    RingHom.id_apply] at h2 h3
  norm_num at h2 h3
  have p2 : (0 : ℚ) < 2 ^ n := by positivity
  have p2' : (0 : ℚ) < 2 ^ i := by positivity
  have p3 : (0 : ℚ) < 3 ^ n := by positivity
  have p3' : (0 : ℚ) < 3 ^ i := by positivity
  have hc1 : 0 < c := by
    by_contra hcn
    push Not at hcn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hcn p2'.le]
  nlinarith [mul_pos hc1 p3']

end DartLean
