module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Localization.Ideal
public import DartLean.Attributes
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open scoped LaurentPolynomial

namespace DartLean

@[implicit_reducible]
def R_175 := LaurentPolynomial ℚ

noncomputable instance : CommRing R_175 := inferInstanceAs (CommRing (LaurentPolynomial ℚ))

instance : IsDomain R_175 := inferInstanceAs (IsDomain (LaurentPolynomial ℚ))

-- `ℚ[X]` is a PID (Euclidean domain), and any ideal `J` of its localization `ℚ[T;T⁻¹]` equals
-- the extension of its contraction `J.under (Polynomial ℚ)` (`IsLocalization.map_under`); since
-- the contraction is principal (PID), so is its extension (image of a singleton span).
instance : IsPrincipalIdealRing R_175 := by
  dsimp [R_175]
  constructor
  intro J
  have hmap := IsLocalization.map_under (Submonoid.powers (Polynomial.X : Polynomial ℚ))
    (LaurentPolynomial ℚ) J
  obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (Ideal.under (Polynomial ℚ) J)
  refine ⟨algebraMap (Polynomial ℚ) (LaurentPolynomial ℚ) a, ?_⟩
  rw [← hmap, ha, Ideal.map_span, Set.image_singleton]

theorem R_175_not_isField : ¬ IsField R_175 := by
  dsimp [R_175]
  intro hfield
  have hne : (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℚ) ≠ 0 := by
    intro h
    have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℚ) (Units.mk0 (2 : ℚ) (by norm_num))) h
    rw [map_sub, LaurentPolynomial.eval₂_T, map_zero] at this
    norm_num at this
  let := hfield.toField
  have hu : IsUnit (LaurentPolynomial.T 1 - 1 : LaurentPolynomial ℚ) := isUnit_iff_ne_zero.mpr hne
  have hu' := hu.map (LaurentPolynomial.eval₂ (RingHom.id ℚ) (1 : ℚˣ))
  rw [map_sub, LaurentPolynomial.eval₂_T] at hu'
  norm_num at hu'

attribute [dart_ring] R_175

end DartLean
