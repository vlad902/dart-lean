module

public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section

universe u

namespace DartLean

/-!
# Localizing a field at a prime

A one-lemma file: in a field the only prime ideal is `⊥`, so `p.primeCompl = K \ {0}` consists of
units and `K ≃+* K_𝔭`.  This is what makes "a field satisfies `P`" cheap for every property of the
excellent-ring family (`P_116`, `P_117`, `P_118`, `P_121`, `P_133`, …), each of which is stated as
a condition on the localizations at primes — and those field witnesses are in turn what feeds the
`MP_6` refuter `not_MP_6_of_booleanWitness` (`DartLean/Slop/Products/PiBooleanProducts.lean`).
-/

/-- **A field is its own localization at any prime.**  Every prime of a field is `⊥`, so every
element of `p.primeCompl` is nonzero, hence a unit, and `IsLocalization.atUnits` applies. -/
theorem Field.localizationAtPrime_ringEquiv (K : Type u) [Field K] (p : Ideal K) [hp : p.IsPrime] :
    Nonempty (K ≃+* Localization.AtPrime p) := by
  have hbot : p = ⊥ := (Ideal.eq_bot_or_top p).resolve_right hp.ne_top
  refine ⟨(IsLocalization.atUnits K p.primeCompl ?_).toRingEquiv⟩
  intro x hx
  have hx0 : x ≠ 0 := fun h => hx (by rw [hbot, h]; exact Ideal.zero_mem _)
  exact isUnit_iff_ne_zero.2 hx0

/-- The localization of a field at a prime is a field. -/
@[instance_reducible]
noncomputable def Field.localizationAtPrimeField (K : Type u) [Field K] (p : Ideal K)
    [p.IsPrime] : Field (Localization.AtPrime p) :=
  ((Field.localizationAtPrime_ringEquiv K p).some.symm.toMulEquiv.isField
    (Field.toIsField K)).toField

end DartLean
