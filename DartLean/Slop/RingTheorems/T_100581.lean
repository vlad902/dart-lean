module

public import DartLean.Slop.Valuation.ValuationHelpers
public import DartLean.Slop.RingProperties.P_172.Def
public import DartLean.Slop.RingProperties.P_142.Def
public import DartLean.Slop.RingProperties.P_145.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100581` — valuation domain ∧ J-0 ⟹ Goldman domain

**Proof.**  Let `V` be a valuation domain and `U ⊆ Spec V` a nonempty open set of regular points
(`P_142`; a regular point is a prime `P` with `V_P` a regular local ring in Mathlib's sense, which
includes Noetherianity).  `U` contains a nonempty basic open `D(f)`, so `f ≠ 0`.

* If `f` lies in every nonzero prime, `V[f⁻¹]` is the fraction field: `V` is Goldman.
* Otherwise some nonzero prime `P ∌ f` lies in `D(f) ⊆ U`, so `V_P` is a Noetherian valuation
  domain, whose only nonzero prime is its maximal ideal (Mathlib's
  `tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain`).  A nonzero prime `Q ⊆ P` extends to a
  nonzero prime of `V_P`, so `Q = P`: `P` is the smallest nonzero prime (primes of `V` are
  totally ordered), and any `u ∈ P ∖ 0` lies in every nonzero prime.

(`ValuationHelpers.P_145_of_regular_open`.)  The rule depends on "regular point" meaning
*Noetherian* regular local ring: for a coherent-regular notion every valuation domain would be
regular at every point and the rule would fail.  Folklore (cf. I. Kaplansky, *Commutative
Rings*, revised ed., University of Chicago Press, 1974, §1-3); no source stating this rule was
found, so `citation: []`.
-/

variable {R : Type u} [Ring R]

/-- **T_100581** (`0:172 ∧ 0:142 ⟹ 0:145`): *a J-0 valuation domain is a Goldman domain.* -/
@[dart_ring_theorem]
theorem T_100581 : P_172 R ∧ P_142 R → P_145 R := by
  rintro ⟨⟨hc, ⟨_, hpre⟩, hdom⟩, ⟨_, U, hU, hne, hsub⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : ValuationRing R := { toPreValuationRing := hpre }
  exact ValuationHelpers.P_145_of_regular_open hU hne hsub

end DartLean
