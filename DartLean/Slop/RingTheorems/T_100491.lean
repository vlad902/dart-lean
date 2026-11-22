module

public import DartLean.Slop.RingTheorems.T_100118
public import DartLean.Slop.RingTheorems.T_520
public import DartLean.Slop.Rings.R_100192.Def

@[expose] public section

universe u

namespace DartLean

/-- **T_100491** (not a DaRT `LOG` id; the proposed row is `T_100491/LOG.yaml`): *"ring is almost
maximal ring `===>` ring is finite uniform dimension on the left and right."*

**Citation.** The non-domain case is `T_100118_gen` (almost maximal and not a domain ⟹ maximal
ring: W. Brandal, *Commutative Rings whose Finitely Generated Modules Decompose*, LNM 723 (1979),
end of §2), followed by `T_522` / `T_520` (maximal ⟹ linearly compact ⟹ finite uniform
dimension: D. Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. 75 (1953), §1). The
domain case is a two-line argument (`DartLean.R_100192.P_85_left_of_isDomain`) with nothing to cite.

**Strengthening.** The original row concludes finite uniform dimension on the right; the
proof gives both sides (they agree for a commutative ring). -/
@[dart_ring_theorem]
theorem T_100491 {R : Type u} [Ring R] (h : P_174 R) : P_85.left R ∧ P_85.right R := by
  have hc' : IsMulCommutative R := h.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hl : P_85.left R := by
    by_cases hd : P_8 R
    · have : IsDomain R := hd
      exact DartLean.R_100192.P_85_left_of_isDomain
    · exact T_520 (T_100118 ⟨h, hd⟩).2
  exact ⟨hl, P_85.well_defined (RingEquiv.toOpposite R) hl⟩

end DartLean
