module

public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.RingProperties.P_143.Def
public import TauCeti.RingTheory.AdicCompletion.Nilpotent

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART's `LOG_000362`: "ring is commutative AND ring is local AND ring is nilpotent radical
===> ring is complete local" (`PROP_000001` ∧ `PROP_000023` ∧ `PROP_000021` ⟹ `PROP_000143`,
`variety = 0`, side code `0` throughout).

`P_21` ("nilpotent radical") is `IsNilpotent (Ring.jacobson R)`, and for a local ring
`Ring.jacobson R = IsLocalRing.maximalIdeal R` (`IsLocalRing.ringJacobson_eq_maximalIdeal`).  So
some power of the maximal ideal is `⊥`, the `m`-adic filtration is eventually zero, and `R` is
`m`-adically complete for the cheapest possible reason — the `m`-adic topology is discrete
(`TauCeti.isAdicComplete_of_pow_smul_eq_bot`).  `P_143`'s localness component is `P_23` verbatim.

All four properties are `SymmetricRingProperty`s, so no sidedness is involved, and no hypothesis
beyond DART's is needed.  (The `P_1` conjunct is redundant in this repo: `P_23`, `P_21` and `P_143`
are all `commutative_only` in DART, so `P_143`'s own commutativity witness could equally be taken
from `P_143`'s side of the statement — but DART lists it, so it is listed here.) -/
@[dart_ring_theorem]
theorem T_362 : P_1 R ∧ P_23 R ∧ P_21 R → P_143 R := by
  dsimp [P_1, P_23, P_21, P_143]
  rintro ⟨hcomm, hloc, n, hn⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let := hloc
  refine ⟨hcomm, hloc, TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := n) ?_⟩
  rw [← IsLocalRing.ringJacobson_eq_maximalIdeal]
  simpa using congrArg (· • (⊤ : Submodule R R)) hn

end DartLean
