module

public import DartLean.Slop.RingProperties.P_145.Def
public import DartLean.Slop.Excellence.ExcellenceRulesBasic
public import DartLean.Slop.RingProperties.P_142.Def

@[expose] public section

universe u

namespace DartLean

open ExcellenceRulesBasic

/-- **T_100389** (not a DaRT `LOG` id; the proposed row is `T_100389/LOG.yaml`): *"ring is Goldman
domain `===>` ring is J-0."*

No published source (`citation: []`).  With `Frac R = R[u⁻¹]`, a prime `q` missing `u` extends
to a prime of the field `Frac R`, which is `0`, so `q = 0` (`eq_bot_of_isLocalization_away`).
Hence the nonempty open set `D(u)` is `{0}`, and `R_(0) = Frac R` is a field, a regular local
ring.  Statement identical to the entry. -/
@[dart_ring_theorem]
theorem T_100389 {R : Type u} [Ring R] (h : P_145 R) : P_142 R := by
  obtain ⟨hc, hdom, u, hu, hloc⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨hc, J0_of_isLocalization_away hu⟩

end DartLean
