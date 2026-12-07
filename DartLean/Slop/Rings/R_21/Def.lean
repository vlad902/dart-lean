module

public import DartLean.Slop.Polynomial.RatFuncCountable
public import DartLean.Slop.Rings.R_73.P_69
public import Mathlib.Algebra.Field.ULift

@[expose] public section

open Multiplicative Polynomial

namespace DartLean

universe u

/-! # DART `RING_000021`: the twisted polynomial ring `k[x; σ]`

DaRT: *Twisted polynomials `k[x;σ]` for a countable division ring `k` with endomorphism `σ` which
isn't an automorphism.  The twist is given by `xa = σ(a)x`.*

`k` and `σ` are free parameters, so `R_21` is an explicit function of `R_21.Param`; every cell
about it is stated for an arbitrary `prm`.

"isn't an automorphism" is recorded verbatim as `¬ Function.Bijective σ`; since a ring
homomorphism out of a division ring is injective, `R_21.param_σ_not_surjective` turns it into
non-surjectivity.  Mathlib's `SkewPolynomial` twists by
`X · a = φ(a) · X`, which is DaRT's `xa = σ(a)x`, with `φ` read off a
`MulSemiringAction (Multiplicative ℕ)` instance — here `prm.σ.powersMulSemiringAction`.

The witness is Bergman's `α : ℚ(X) → ℚ(X)`, `r(X) ↦ r(X²)` (`Rings/R_73/Def.lean`): `ℚ(X)` is a
countable field and `X ∉ α(ℚ(X)) = ℚ(X²)` (`X_notMem_range_alphaRat`).  It is transported into
`Type u` along `ULift`. -/

/-- DaRT's free parameter for `RING_000021`: a countable division ring `k` together with a ring
endomorphism `σ` of `k` that is not an automorphism. -/
structure R_21.Param where
  /-- The coefficient division ring. -/
  k : Type u
  [divisionRing : DivisionRing k]
  [countable : Countable k]
  /-- The twisting endomorphism. -/
  σ : k →+* k
  /-- `σ` is not an automorphism. -/
  σ_not_bijective : ¬ Function.Bijective σ

attribute [instance] R_21.Param.divisionRing R_21.Param.countable

/-! ### The witness: `ℚ(X)` with `α : r(X) ↦ r(X²)`, lifted to `Type u` -/

/-- `ℚ(X)`, in `Type u`. -/
abbrev RatFuncU : Type u := ULift.{u} (RatFunc ℚ)

/-- Bergman's `α`, transported to `ULift.{u} ℚ(X)`. -/
noncomputable def alphaRatU : RatFuncU.{u} →+* RatFuncU.{u} :=
  ((ULift.ringEquiv : RatFuncU.{u} ≃+* RatFunc ℚ).symm.toRingHom).comp
    (alphaRat.comp (ULift.ringEquiv : RatFuncU.{u} ≃+* RatFunc ℚ).toRingHom)

theorem alphaRatU_down (r : RatFuncU.{u}) : (alphaRatU r).down = alphaRat r.down := rfl

/-- `α` is not surjective, hence not an automorphism: `X` is not of the form `r(X²)`. -/
theorem alphaRatU_not_surjective : ¬ Function.Surjective alphaRatU.{u} := by
  intro h
  obtain ⟨r, hr⟩ := h (ULift.up (algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X))
  exact X_notMem_range_alphaRat r.down (by rw [← alphaRatU_down, hr])

theorem alphaRatU_not_bijective : ¬ Function.Bijective alphaRatU.{u} :=
  fun h => alphaRatU_not_surjective h.2

/-- Vacuity guard: an empty `Param` would make every cell about `R_21` vacuously true. -/
instance R_21.Param.nonempty : Nonempty R_21.Param.{u} := by
  have : Countable (RatFunc ℚ) := countable_ratFunc_rat
  exact ⟨{ k := RatFuncU.{u}, σ := alphaRatU, σ_not_bijective := alphaRatU_not_bijective }⟩

/-- `σ` is injective, being a ring homomorphism out of a division ring. -/
theorem R_21.param_σ_injective (prm : R_21.Param.{u}) : Function.Injective prm.σ :=
  prm.σ.injective

/-- Since `σ` is automatically injective, DaRT's "isn't an automorphism" means "isn't
surjective". -/
theorem R_21.param_σ_not_surjective (prm : R_21.Param.{u}) :
    ¬ Function.Surjective prm.σ :=
  fun h => prm.σ_not_bijective ⟨R_21.param_σ_injective prm, h⟩

/-- The action of `Multiplicative ℕ` on `k` by the iterates of `σ`, as `SkewPolynomial`
requires. -/
noncomputable instance r21Action (prm : R_21.Param.{u}) :
    MulSemiringAction (Multiplicative ℕ) prm.k :=
  prm.σ.powersMulSemiringAction

/-- **DART `RING_000021`**: the twisted polynomial ring `k[x; σ]`, with `x · a = σ(a) · x`. -/
@[implicit_reducible]
def R_21 (prm : R_21.Param.{u}) : Type u := SkewPolynomial prm.k

noncomputable instance (prm : R_21.Param.{u}) : Ring (R_21 prm) :=
  inferInstanceAs (Ring (SkewPolynomial prm.k))

instance (prm : R_21.Param.{u}) : Nontrivial (R_21 prm) :=
  inferInstanceAs (Nontrivial (SkewPolynomial prm.k))

/-- `k[x; σ]` is a domain: `k` is, and `σ` is injective
(`SkewPolynomial.isDomain_of_injective`). -/
instance (prm : R_21.Param.{u}) : IsDomain (R_21 prm) :=
  SkewPolynomial.isDomain_of_injective (R := prm.k) (R_21.param_σ_injective prm)

attribute [dart_ring] R_21

end DartLean
