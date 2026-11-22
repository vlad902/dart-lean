module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_176.Def
public import DartLean.Slop.Completion.LinearCompactSemiNoetherian
public import DartLean.Slop.RingTheorems.T_562

@[expose] public section

universe u

namespace DartLean

/-! # `T_100329` — a linearly compact ring is left Noetherian iff left semi-Noetherian

**Citation** (`T_100329/CITE.yaml`): R. Wisbauer, *Foundations of Module and Ring Theory*,
Gordon and Breach (1991), 41.10(2)(ii): a linearly compact module `M` is Noetherian iff
`Rad U ≠ U` for every nonzero submodule `U` (i.e. every nonzero submodule has a maximal
submodule), applied to `M = _R R`.

The statement is exactly the entry (no generalization).  The module-level theorem is
`IsLinearlyCompact.isNoetherian_of_hasMaxSubmodules` (`DartLean/Slop/Completion/LinearCompactSemiNoetherian.lean`);
the forward direction needs no linear compactness (`T_562`). -/

variable {R : Type u} [Ring R]

/-- **T_100329, left-handed** (Wisbauer 41.10(2)(ii)): for a (left) linearly compact ring, left
Noetherian ⟺ left semi-Noetherian. -/
@[dart_ring_theorem]
theorem T_100329 :
    P_170.left R ∧ P_64.left R ↔ P_170.left R ∧ P_176.left R :=
  and_congr_right_iff.mpr fun hlc => ⟨T_562, fun h => isNoetherianRing_iff.mpr
    (((p170_left_iff_isLinearlyCompact R).mp hlc).isNoetherian_of_hasMaxSubmodules h)⟩

/-- **T_100329, right-handed** (the DaRT mirror). -/
theorem T_100329_mirror (hlc : P_170.right R) : P_64.right R ↔ P_176.right R :=
  (and_congr_right_iff.mp (T_100329 (R := Rᵐᵒᵖ)) hlc)

end DartLean
