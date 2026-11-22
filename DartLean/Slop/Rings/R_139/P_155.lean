module

public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Rings.R_139.Def

@[expose] public section

open Polynomial TrivSqZeroExt

namespace DartLean

/-- `ℤ[X]/(X², 8)` is **not** Armendariz.

With `ε = X` (so `ε² = 0`) put `f = ε + 2T` and `g = 2ε + 4T` in `R_139[T]`.  Then

* the constant coefficient of `fg` is `ε·2ε = 0`;
* the `T`-coefficient is `ε·4 + 2·2ε = 4ε + 4ε = 8ε = 0`;
* the `T²`-coefficient is `2·4 = 8 = 0`;

so `fg = 0`, yet `f₀·g₁ = ε·4 = 4ε ≠ 0`.

This is the standard witness for Anderson–Camillo's theorem that `S[X]/(X²)` is Armendariz iff
`S` is reduced (D. D. Anderson and V. Camillo, *Armendariz rings and Gaussian rings*, Comm.
Algebra 26 (1998), 2265–2272): `S = ℤ/8` is not reduced, since `4² = 0`. -/
@[dart_ring_property]
theorem not_P_155_R_139 : ¬ P_155 R_139 := by
  dsimp [P_155]
  intro h
  set a : R_139 := inr 1 with ha
  set b : R_139 := inl 2 with hb
  set c : R_139 := inr 2 with hc
  set d : R_139 := inl 4 with hd
  have hac : a * c = 0 := by rw [ha, hc]; decide
  have hadbc : a * d + b * c = 0 := by rw [ha, hb, hc, hd]; decide
  have hbd : b * d = 0 := by rw [hb, hd]; decide
  have hfg : (C a + C b * Polynomial.X) * (C c + C d * Polynomial.X) = 0 := by
    have key : (C a + C b * Polynomial.X) * (C c + C d * Polynomial.X)
        = C (a * c) + C (a * d + b * c) * Polynomial.X
          + C (b * d) * Polynomial.X ^ 2 := by
      simp only [Polynomial.C_mul, Polynomial.C_add]
      ring
    rw [key, hac, hadbc, hbd]
    simp
  have h0 := h _ _ hfg 0 1
  have hf0 : (C a + C b * Polynomial.X).coeff 0 = a := by simp
  have hg1 : (C c + C d * Polynomial.X).coeff 1 = d := by simp
  rw [hf0, hg1] at h0
  have had : a * d = s_139 := by rw [ha, hd]; decide
  rw [had] at h0
  exact s_139_ne_zero h0

end DartLean
