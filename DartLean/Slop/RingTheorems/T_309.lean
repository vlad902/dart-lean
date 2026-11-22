module

public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.RingProperties.P_10.Def

public import Mathlib.RingTheory.LocalProperties.Reduced

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000309`: "ring is normal ===> ring is reduced".

`P_118` ("normal") is the genuine *local* condition of Stacks
[037B](https://stacks.math.columbia.edu/tag/037B): `R` is commutative and `Localization.AtPrime p`
is an integrally closed **domain** for every prime `p`. It is emphatically *not*
`IsDomain R ∧ IsIntegrallyClosed R` — a normal ring need not be a domain (`ℤ × ℤ`, `𝔽₂ × 𝔽₂`) —
so this implication is real content and not a projection out of a bundled conjunction.

Proof: reducedness is a local property. Each `Localization.AtPrime m` at a *maximal* `m` is a
domain by hypothesis (maximal ideals are prime), hence reduced, and `isReduced_ofLocalizationMaximal`
lifts that back to `R`. Concretely this is the injectivity of `R → ∏_m R_m`: a nilpotent `x` dies
in every `R_m` because each `R_m` is a domain, so `x = 0`.

Only the `IsDomain` half of `P_118`'s local conjunction is used; integral closedness of the
localizations is irrelevant to reducedness. Both properties are symmetric
(`SymmetricRingProperty`), so no handedness question arises. -/
@[dart_ring_theorem]
theorem T_309 : P_118 R → P_10 R := by
  dsimp [P_118, P_10]
  rintro ⟨hcomm, h⟩
  let : CommRing R := IsMulCommutative.instCommRing
  refine isReduced_ofLocalizationMaximal R ?_
  intro J hJ
  have : J.IsPrime := hJ.isPrime
  have : IsDomain (Localization.AtPrime J) := (h J).1
  infer_instance

end DartLean
