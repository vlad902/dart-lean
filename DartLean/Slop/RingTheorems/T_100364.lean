module

public import DartLean.Slop.ChainConditions.SemiNoetherianRadical
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_77.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100364` — right serial and right semi-Noetherian ⟹ right Noetherian

**Citation:** none (`citation: []`).  A bounded search (Shock, *Dual generalizations of the
Artinian and Noetherian conditions*, Pacific J. Math. 54 (1974); Faith, *Rings whose modules have
maximal submodules*, Publ. Mat. 39 (1995); Xue, *Quasi-Hamsher modules and quasi-max rings*, Math.
J. Okayama Univ. 39 (1997); web search) found no published statement.

The statement is exactly the entry (`3 ∧ 3 ⟹ 3`), with its mirror `T_100364_left`.  The helper
`SemiNoetherianRadical.isNoetherianRing_of_chain_decomposition` is slightly more general: it needs
only `⨆ i, f i = ⊤` with each `f i` uniserial, not the independence of the summands.  Proof: in a
uniserial summand `U`, a nonzero `N ≤ U` has a maximal submodule `M`; for `x ∈ N ∖ M`,
comparability gives `M < R x ≤ N`, so `N = R x`.  Hence each summand is a Noetherian module, `1`
lies in finitely many summands, and a finite sum of Noetherian submodules is Noetherian. -/

variable {R : Type u} [Ring R]

/-- Mirror of `T_100364` (left-handed form): *left serial ∧ left semi-Noetherian ⟹ left
Noetherian*. -/
theorem T_100364_left : P_77.left R ∧ P_176.left R → P_64.left R := by
  rintro ⟨⟨ι, f, -, hsup, hchain⟩, hP⟩
  exact SemiNoetherianRadical.isNoetherianRing_of_chain_decomposition hP hsup hchain

/-- **T_100364** (DaRT side codes `3 ∧ 3 ⟹ 3`): *right serial ∧ right semi-Noetherian ⟹ right
Noetherian*. -/
@[dart_ring_theorem]
theorem T_100364 : P_77.right R ∧ P_176.right R → P_64.right R :=
  T_100364_left (R := Rᵐᵒᵖ)

end DartLean
