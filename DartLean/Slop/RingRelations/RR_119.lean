module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_85.Def
public import DartLean.Slop.Rings.R_151.Def
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum

@[expose] public section

namespace DartLean

open IsDedekindDomain NumberField

/-- `RINGRELATION_000119`: `RING_000085` (ℚ_2) `IMAGE_OF` `RING_000151` (𝔸_ℚ, the adele ring of
`ℚ`). The surjection is `𝔸_ℚ → 𝔸_ℚ,f → v.adicCompletion ℚ ≃ ℚ_2`: project to the finite
adeles, evaluate at the height-one prime `v` of `ℤ` over `2`, and transport along Mathlib's
`Padic.adicCompletionEquiv`. It is split by `RestrictedProduct.single` (value `x` at `v`, `0`
elsewhere). -/
@[dart_ring_rel]
theorem RR_119 : ImageOf R_85 R_151 := by
  classical
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let v : HeightOneSpectrum ℤ := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm p
  let e := (Padic.adicCompletionEquiv ℤ p).symm
  let ev : FiniteAdeleRing ℤ ℚ →+* v.adicCompletion ℚ :=
    RestrictedProduct.evalRingHom (fun w : HeightOneSpectrum ℤ ↦ w.adicCompletion ℚ) v
  refine ⟨(e.toRingEquiv.toRingHom.comp ev).comp (RingHom.snd _ _), ?_⟩
  intro x
  refine ⟨(0, RestrictedProduct.single
    (fun w : HeightOneSpectrum ℤ ↦ w.adicCompletionIntegers ℚ) v (e.symm x)), ?_⟩
  change e (RestrictedProduct.single (fun w : HeightOneSpectrum ℤ ↦ w.adicCompletionIntegers ℚ) v (e.symm x) v) = x
  rw [RestrictedProduct.single_eq_same, ContinuousAlgEquiv.apply_symm_apply]

end DartLean
