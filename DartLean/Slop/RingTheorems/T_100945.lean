module

public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.RingProperties.P_131.Def
public import DartLean.Slop.RingProperties.P_166.Def
public import DartLean.Slop.Dimension.CatenaryLowDim
public import DartLean.Slop.Dimension.JacobsonHLocal

@[expose] public section

universe u

namespace DartLean

/-! # `T_100945` — Jacobson ∧ h-local domain ⟹ catenary

**Proof.**  Let `R` be a Jacobson h-local domain and `P ≠ 0` a prime.  `P` lies in a unique maximal
ideal `M` (h-local), and `P` is the intersection of the maximal ideals containing it (Jacobson), so
`P = M` (`JacobsonHLocal.isMaximal_of_isPrime`).  Hence `dim R ≤ 1`, and a ring of dimension
`≤ 1` (indeed `≤ 2`) is catenary (`isCatenaryOrder_of_ringKrullDim_le_one`).

Only the "unique maximal ideal over each nonzero prime" half of h-local is used.  The conclusion
cannot be strengthened to universally catenary: `k + x·k(t)[x]` is a one-dimensional h-local
Jacobson domain whose integral closure is not Prüfer, so it is not universally catenary (A. Bouvier,
D. E. Dobbs, M. Fontana, *Universally catenarian integral domains*, Adv. Math. 72 (1988) 211–238,
§6).  Jacobson cannot be dropped: a valuation domain whose primes form a chain of type `ω + 1` is
local (so h-local) and has no saturated chain from `0` to its maximal ideal.

Elementary; DaRT's publications were searched and no source states this rule, so `citation: []`. -/

variable {R : Type u} [Ring R]

/-- **T_100945** (matching `T_100945/LOG.yaml`, side codes `0:125 ∧ 0:166 ⟹ 0:131`):
*Jacobson ∧ h-local domain ⟹ catenary.* -/
@[dart_ring_theorem]
theorem T_100945 : P_125 R ∧ P_166 R → P_131 R := by
  rintro ⟨⟨hc, hjac⟩, ⟨_, hdom, hhl⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsJacobsonRing R := hjac
  have : IsDomain R := hdom
  exact ⟨hc, isCatenaryOrder_of_ringKrullDim_le_one R (JacobsonHLocal.ringKrullDim_le_one hhl)⟩

end DartLean
