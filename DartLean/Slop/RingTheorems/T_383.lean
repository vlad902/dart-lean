module

public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.RingProperties.P_147.Def
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000383`: *"ring is semisimple `===>` ring is PCI ring on the left and right."*

`P_5` (semisimple) is a `SymmetricRingProperty`; `P_147` (PCI = "proper cyclics are injective") is
a plain `RingProperty`, and DART records the conclusion with side code `1` ("left and right"),
i.e. a genuine **conjunction** — hence `P_147.left R ∧ P_147.right R` rather than the usual
single-sided `.left`.  Both conjuncts are available because `P_5` is symmetric: `.right R` is by
definition `.left Rᵐᵒᵖ`, and `IsSemisimpleRing Rᵐᵒᵖ` follows from `P_5.symmetric`.

**The rule is true but nearly degenerate.** Over a semisimple ring *every* module is injective
(`Module.injective_of_isSemisimpleRing`, itself a consequence of every module being semisimple),
so the properness side condition `¬ Nonempty ((R ⧸ I) ≃ₗ[R] R)` in `P_147` is never used: the
quotients `R ⧸ I` are injective whether proper or not.  In the literature "PCI ring" is
interesting only in the guise of Faith's theorem (*right PCI and not semisimple ⟹ right PCI
domain*), where semisimple rings are the trivial examples; DART's rule records exactly that
triviality.

The zero ring is semisimple and satisfies the conclusion, every module over it being
injective. -/
@[dart_ring_theorem]
theorem T_383 : P_5 R → P_147.left R ∧ P_147.right R := by
  dsimp [P_5, P_147]
  intro h
  have : IsSemisimpleRing R := h
  have : IsSemisimpleRing Rᵐᵒᵖ := P_5.symmetric h
  exact ⟨fun I _ => Module.injective_of_isSemisimpleRing R _,
         fun I _ => Module.injective_of_isSemisimpleRing Rᵐᵒᵖ _⟩

end DartLean
