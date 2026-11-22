module

public import DartLean.Slop.Injectivity.PCIStructure

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is PCI ring on the right `===>` ring is compressible."*

**Citation** (`T_100402/CITE.yaml`): C. Faith, *When are proper cyclics injective?*, Pacific J.
Math. **45** (1973), no. 1, 97–112, main theorem: a right PCI ring is semisimple Artinian or a
(simple, right semihereditary, right Ore) domain.  The Lean structure theorem used is
`Damiano.thm1` (`DartLean/Slop/Injectivity/PCI.lean`).

**Proof** (`p144_of_isLeftPCIRing`, `DartLean/Slop/Injectivity/PCIStructure.lean`, applied at `Rᵐᵒᵖ`).  A
semisimple ring is a principal ideal ring, hence compressible (`p144_of_isPrincipalIdealRing`,
which is how T_100401 covers this case rather than the "product of simple rings" route of the entry);
a domain is Abelian, hence compressible (`T_370`).

**Over the entry.**  Same statement; the mirror (left PCI ⟹ compressible) is
`p144_of_isLeftPCIRing`. -/
@[dart_ring_theorem]
theorem T_100402 : P_147.right R → P_144 R := fun h =>
  (SymmetricRingProperty.symmetric_iff R P_144).mpr (p144_of_isLeftPCIRing (R := Rᵐᵒᵖ) h)

end DartLean
