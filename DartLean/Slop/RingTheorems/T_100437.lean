module

public import DartLean.Slop.Regular.ICAndACCPRules
public import DartLean.Slop.RingProperties.P_147.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100437` — a right PCI ring has ACC on principal left ideals

**Citation** (`T_100437/CITE.yaml`): R. F. Damiano, *A right PCI ring is right Noetherian*,
Proc. Amer. Math. Soc. 77 (1979), no. 1, 11–14 (DaRT `PUB_000066`), with C. Faith, *When are
proper cyclics injective?*, Pacific J. Math. 45 (1973), no. 1, 97–112, Theorem 14 (a right PCI
ring is semisimple or a simple domain) and Proposition 19.3 (`R / I` is semisimple for every
nonzero right ideal `I` of a non-semisimple right PCI domain).  All three are already formalized
in `DartLean/Slop/Injectivity/PCI.lean` (left-handed: `Damiano.thm1`,
`Damiano.isSemisimpleModule_quotient_of_isEssential`).

**Proof** (`ICAndACCP.p88_right_of_isLeftPCIRing`, then transported to `Rᵐᵒᵖ`): semisimple rings
are Noetherian on both sides.  Otherwise `R` is a domain and every `R / R c` (`c ≠ 0`) is a
semisimple cyclic module, hence Artinian.  For `a₁ R ⊊ a₂ R ⊊ ⋯` write `a₁ = aₙ bₙ`; the left
ideals `R bₙ` strictly descend between `R a₁` and `R` (equality would give `s r = 1`, hence
`r s = 1` in a domain, collapsing the chain), contradicting the Artinian property of `R / R a₁`.

**Generality.**  Exactly the entry; the helper `ICAndACCP.p88_right_of_isDomain_of_isArtinian`
records the stronger intermediate fact (a domain in which every `R / R c`, `c ≠ 0`, is Artinian
has ACC on principal ideals on the other side). -/

variable {R : Type u} [Ring R]

/-- Mirror of **T_100437**: a left PCI ring has ACC on principal right ideals. -/
theorem T_100437_mirror : P_147.left R → P_88.right R := ICAndACCP.p88_right_of_isLeftPCIRing

/-- **T_100437**: a right PCI ring has ACC on principal left ideals. -/
@[dart_ring_theorem]
theorem T_100437 : P_147.right R → P_88.left R := fun h =>
  (RingProperty.left_iff_right_op R).mpr (ICAndACCP.p88_right_of_isLeftPCIRing (R := Rᵐᵒᵖ) h)

end DartLean
