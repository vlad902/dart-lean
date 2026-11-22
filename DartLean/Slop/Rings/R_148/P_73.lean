module

public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Rings.R_148.Base

@[expose] public section

namespace DartLean

open DartLean.SkewPolynomial in
/-- **`RING_000148` is left nonsingular** (`PROP_000073`, `has:2`).  Let `x ≠ 0` with leading
coefficient `r`.  If `y = f·r ≠ 0` (so `y ∈ R r`) kills `x` on the left, the top coefficient of
`y x` is `y_J σ^J(r) = 0`, where `y_J = f_J σ^J(r)`; hence `y_J² = f_J · y_J σ^J(r) = 0` and
`y_J = 0` since `T` is reduced — a contradiction.  So `R r ∩ l(x) = 0` and `l(x)` is not
essential. -/
@[dart_ring_property]
theorem P_73_left_R_148 : P_73.left R_148 := by
  change IsLeftNonsingular (SkewPolynomial R_158)
  intro x hx
  by_contra hx0
  set r := leadingCoeff x with hr
  have hr0 : r ≠ 0 := leadingCoeff_ne_zero hx0
  have hK : (Ideal.span {SkewPolynomial.C r} : Ideal (SkewPolynomial R_158)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact fun h => hr0 (SkewPolynomial.C_eq_zero.mp h)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hx _ hK)
  obtain ⟨hyx, hyK⟩ := Submodule.mem_inf.mp hy
  rw [mem_leftAnnihilator_singleton] at hyx
  obtain ⟨f, rfl⟩ := Ideal.mem_span_singleton'.mp hyK
  set J := natDegree (f * SkewPolynomial.C r)
  have htop := coeff_natDegree_add_mul (f * SkewPolynomial.C r) x
  rw [hyx, SkewPolynomial.coeff_zero, ← hr] at htop
  have hyJ : leadingCoeff (f * SkewPolynomial.C r) = SkewPolynomial.coeff f J *
      ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)^[J] r :=
    R_148.coeff_mul_C r f J
  have hsq : leadingCoeff (f * SkewPolynomial.C r) ^ 2 = 0 := by
    rw [sq, show leadingCoeff (f * SkewPolynomial.C r) * leadingCoeff (f * SkewPolynomial.C r)
      = SkewPolynomial.coeff f J * (leadingCoeff (f * SkewPolynomial.C r) *
        ((SkewPolynomial.φ : R_158 →+* R_158) : R_158 → R_158)^[J] r) by rw [hyJ]; ring,
      ← htop, mul_zero]
  exact leadingCoeff_ne_zero hy0 (IsReduced.eq_zero _ ⟨2, hsq⟩)

end DartLean
