module

public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.CommutativeAlgebra.NormalAscent
public import DartLean.Slop.CommutativeAlgebra.NormalLocus
public import DartLean.Slop.CommutativeAlgebra.CuspSubalgebra
public import DartLean.Slop.Rings.R_89.Def

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000089 = ℚ[x, y]/(x² − y³)` is not regular (`PROP_000116`, **lacks**)

The cusp is singular at the origin.  DART's stated reason — *"`T = x/y` satisfies `T³ − x = 0`
in the fraction field but `T` is not in it"* — is an **integral-closure** argument: it proves
that the ring is not *normal*, not directly that it is not regular.  That still refutes
regularity, because regular ⟹ normal (`IsRegularRing.isNormalRing`, via Auslander–Buchsbaum)
and a normal domain is integrally closed (`IsNormalRing.isIntegrallyClosed`).  The
non-normality is `not_isIntegrallyClosed_R_89`.

That is formalized **without constructing `Frac R`**, via `dvd_of_monic_relation`
(`DartLean/Slop/CommutativeAlgebra/CuspSubalgebra.lean`), in the normalization model `R = ℚ[t², t³] ⊆ ℚ[t]` (`x ↦ t³`, `y ↦ t²`):
the homogenized monic relation `(t³)² + (−t²)·((t³)⁰·(t²)²) + 0·((t³)¹·(t²)¹) = 0` would force
`t² ∣ t³` in an integrally closed domain — but the quotient would be `t`, whose linear coefficient
is `1 ≠ 0`, so `t ∉ R`. -/

/-- `t²`, as an element of `ℚ[t², t³]`. -/
noncomputable def t2_89 : R_89 := ⟨(X : ℚ[X]) ^ 2, X_pow_mem_R_89 (by omega)⟩

/-- `t³`, as an element of `ℚ[t², t³]`. -/
noncomputable def t3_89 : R_89 := ⟨(X : ℚ[X]) ^ 3, X_pow_mem_R_89 (by omega)⟩

theorem t2_89_ne_zero : t2_89 ≠ 0 := by
  simp [t2_89, Subtype.ext_iff]

/-- **`t² ∤ t³` in `ℚ[t², t³]`.**  The only candidate quotient in `ℚ[t]` is `t`, which has a
nonzero linear coefficient. -/
theorem not_t2_dvd_t3 : ¬ (t2_89 ∣ t3_89) := by
  rintro ⟨c, hc⟩
  have hc' : (X : ℚ[X]) ^ 2 * (c : ℚ[X]) = (X : ℚ[X]) ^ 3 := (congrArg Subtype.val hc).symm
  have hX2 : ((X : ℚ[X]) ^ 2) ≠ 0 := pow_ne_zero 2 Polynomial.X_ne_zero
  have hcX : (c : ℚ[X]) = (X : ℚ[X]) := by
    refine mul_left_cancel₀ hX2 ?_
    rw [hc']; ring
  have := mem_R_89.mp c.property
  rw [hcX] at this
  simp at this

/-- **`ℚ[t², t³]` is not integrally closed.** -/
theorem not_isIntegrallyClosed_R_89 : ¬ IsIntegrallyClosed R_89 := by
  intro hic
  refine not_t2_dvd_t3 ?_
  refine dvd_of_monic_relation (R := R_89) t2_89_ne_zero (d := 2) (by omega)
    (fun j => if j = 0 then -t2_89 else 0) ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  apply Subtype.ext
  push_cast [t2_89, t3_89]
  ring

/-- DART records `RING_000089 × PROP_000116` ("regular") as **lacks**. -/
@[dart_ring_property]
theorem not_P_116_R_89 : ¬ P_116 R_89 := by
  rintro ⟨hcomm, hreg⟩
  exact not_isIntegrallyClosed_R_89
    (IsNormalRing.isIntegrallyClosed (IsRegularRing.isNormalRing R_89))

end DartLean
