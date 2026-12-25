module

public import DartLean.Slop.RingProperties.P_159.Def
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Dimension.UniversallyCatenaryPrufer

@[expose] public section

universe u

namespace DartLean

open UCPrufer

variable {R : Type u} [Ring R]

/-- **T_100398**: an arithmetical ring of finite classical Krull dimension is universally
catenary.

**No LOG row.**  The LOG language cannot say "finite dimension", so this theorem has no
`LOG.yaml`.  The instances in dimension `1` and `2` are not recorded either: they follow from
`T_100048` (a commutative ring of dimension at most `2` is catenary) and `T_100584` (arithmetical
and catenary implies universally catenary).  The statement for all finite dimensions does not
follow from those rules.  Its contrapositive is what lets the closure derive
`ringClassicalKrullDim R = ⊤` for an arithmetical ring that is not universally catenary
(`R_37`, `R_105`, `R_151`, `R_179`).

**Source** (Prüfer domains): A. Bouvier, D. E. Dobbs, M. Fontana, *Universally catenarian integral
domains*, Adv. Math. 72 (1988) 211–238, Introduction p. 212 and Theorem 6.2, (4) ⟹ (1), p. 226,
attributed there to S. Malik, J. L. Mott, *Strong S-domains*, J. Pure Appl. Algebra 28 (1983)
249–264, and A. Bouvier, M. Fontana, LNM 1146 (1985) 340–354, Thm 1.2.  Those statements are for
domains.  The generalization to arithmetical rings is this project's: every `R_q` is a chain ring
(`locallyChain_of_distrib`), and finite-dimensional locally-chain rings are universally catenary
(`UCPrufer.isUniversallyCatenaryRing_of_locallyChain`). -/
@[dart_ring_theorem]
theorem T_100398 : P_159 R ∧ ringClassicalKrullDim R ≠ ⊤ → P_132 R := by
  rintro ⟨⟨hc, hdist⟩, hdim⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  rw [ringClassicalKrullDim_eq_ringKrullDim] at hdim
  exact ⟨hc, isUniversallyCatenaryRing_of_locallyChain (lt_top_iff_ne_top.mpr hdim) fun q _ =>
    locallyChain_of_distrib hdist q⟩

end DartLean
