module

public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.Rings.R_127.Noetherian
public import DartLean.Slop.Rings.R_127.QuadraticNormal

@[expose] public section

namespace DartLean

universe u

/-! # `RING_000127` is normal (`PROP_000118`)

Nagata (*Local Rings*, App. Ex. 7, p. 211): `S` is a regular (in particular factorial) local ring,
`z = (y + w)²` is a prime element of `S`, and `char K ≠ 2`; hence `S[X]/(X² − z)` is a normal
local ring.  Here: `S` is a UFD (`R_127.N.uniqueFactorizationMonoid_S`), `z` is prime
(`R_127.N.zS_prime`), `2` is a unit, and `isDomain_isIntegrallyClosed_adjoinRoot_sq_sub`
(`QuadraticNormal.lean`) does the trace/norm computation.

(DaRT's *literal* description does **not** give a normal ring.) -/

namespace R_127

/-- `2` is a unit of `S` (`char K ≠ 2`). -/
theorem isUnit_two_S (prm : R_127.Param.{u}) : IsUnit (2 : S_127 prm) := by
  have := (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero prm.ringChar_ne_two)).map (R_127.N.kS prm)
  rwa [map_ofNat] at this

/-- **`R = S[W]/(W² − z)` is an integrally closed domain** (Nagata). -/
theorem isDomain_isIntegrallyClosed (prm : R_127.Param.{u}) :
    ∃ _ : IsDomain (R_127 prm), IsIntegrallyClosed (R_127 prm) := by
  have := R_127.N.uniqueFactorizationMonoid_S prm
  obtain ⟨hd, hic⟩ := isDomain_isIntegrallyClosed_adjoinRoot_sq_sub (isUnit_two_S prm)
    (R_127.N.zS_prime prm)
  exact ⟨hd, hic⟩

end R_127

/-- **`RING_000127` is normal** (`PROP_000118`).  `P_118` is symmetric. -/
@[dart_ring_property]
theorem P_118_R_127 (prm : R_127.Param.{u}) : P_118 (R_127 prm) := by
  obtain ⟨hd, hic⟩ := R_127.isDomain_isIntegrallyClosed prm
  refine ⟨inferInstance, fun p hp => ⟨?_, ?_⟩⟩
  · exact IsLocalization.isDomain_localization (M := p.primeCompl)
      (Ideal.primeCompl_le_nonZeroDivisors p)
  · exact isIntegrallyClosed_of_isLocalization (Localization.AtPrime p) p.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors p)

end DartLean
