module

public import DartLean.RingProperties.P_151.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingRelations.MatrixPatterns
public import DartLean.Slop.Rings.R_11.Properties
public import DartLean.Slop.Framework.FiniteTypeMetaProperty
public import DartLean.Slop.Rings.R_101640.PiPeriodicWitness

@[expose] public section

/-! # Hand-written refutations for `P_151` (periodic) -/

namespace DartLean

/-- `F₂` is periodic: `x ^ 2 = x` (Fermat). -/
theorem P_151_zmod_two : P_151 (ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro x
  exact ⟨2, one_lt_two, ZMod.pow_card x⟩

/-- DaRT records `PROP_000151` failing `METAPROP_000014` with no witness.  Same witness as
`not_MP_12_P_151`: `Xⁿ ≠ X` in `F₂⟦X⟧` for `n > 1`. -/
@[dart_metaproperty]
theorem not_MP_14_P_151.{u} : ¬ MP_14.{u} P_151 := by
  intro h
  dsimp [MP_14] at h
  obtain ⟨n, hn, hX⟩ := h (P_151.ulift_iff.{0, u}.mpr P_151_zmod_two) PowerSeries.X
  have := congrArg (PowerSeries.coeff 1) hX
  simp [PowerSeries.coeff_X_pow, show 1 ≠ n by omega] at this

section

universe u

/-- Each factor `𝔽_p` is periodic with exponent `p`. -/
theorem P_151_primeFactor (i : R_101640.PrimeIdx.{u}) :
    P_151.left (R_101640.PrimeFactor.{u} i) :=
  R_101640.periodic_primeFactor i

/-- **`∏_{p prime} 𝔽_p` is not periodic**: `(2, 2, …)ⁿ = (2, 2, …)` would force every prime to
divide the fixed positive number `2ⁿ - 2`. -/
theorem not_P_151_primeProd : ¬ P_151.left R_101640.PrimeProd.{u} := fun h =>
  R_101640.not_periodic_twoTuple (h R_101640.twoTuple.{u})

/-- **Arbitrary products — REFUTED.**  The periods `p` of the factors are unbounded, and unlike a
nilpotency index a period cannot simply be raised: it can only be moved along its own cycle, so
infinitely many incompatible cycle lengths admit no common exponent. -/
@[dart_metaproperty]
theorem not_MP_6_P_151 : ¬ MP_6.{u} P_151 := fun h =>
  not_P_151_primeProd (h R_101640.PrimeFactor.{u} P_151_primeFactor)

end

/-- **`MP_15` (finitely generated commutative algebras) — REFUTED**, Rule-I route (field base). `F₂` is periodic (`P_151_zmod_two`), but `F₂[X]` is a finite-type `F₂`-algebra and is not periodic: same witness `X` as `not_MP_12_P_151`. -/
theorem not_P_151_zmod_two_polynomial.{u} : ¬ P_151 (Polynomial (ULift.{u} (ZMod 2))) := by
  intro h
  obtain ⟨n, hn, hX⟩ := h Polynomial.X
  have := congrArg (·.coeff 1) hX
  simp [Polynomial.coeff_X_pow, show 1 ≠ n by omega] at this

@[dart_metaproperty]
theorem not_MP_15_P_151.{u} : ¬ MP_15.{u} P_151 :=
  not_MP_15_of_polynomial (P_151.ulift_iff.mpr P_151_zmod_two) not_P_151_zmod_two_polynomial

end DartLean
