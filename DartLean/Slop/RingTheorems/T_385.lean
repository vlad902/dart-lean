module

public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.RingProperties.P_148.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000385`: *"ring is semisimple ===> ring is max ring on the left and right."*

**Sides.**  The hypothesis `PROP_000005` (semisimple) carries side code `0` and is
`symmetric : true` in DART, so it is the bare `P_5 R`.  The conclusion `PROP_000148` (max ring)
carries side code `1`, "on the left and right", i.e. the conjunction `P_148.left R ∧ P_148.right R`.
`P_148` is a plain `RingProperty` (`symmetric : false` in DART), so both conjuncts have to be
stated.  Since `P_5` is a `SymmetricRingProperty`, `SymmetricRingProperty.imp_left_and_right`
reduces the pair to the single left-handed implication, applied at `R` and at `Rᵐᵒᵖ`.

**Proof.**  `P_148.left R` says: every nonzero left `R`-module has a maximal submodule, spelled
order-theoretically as `∃ N : Submodule R M, IsCoatom N`.  Over a semisimple ring every module is
semisimple, so `Submodule R M` is a complemented modular lattice and in particular `IsCoatomic`;
for `M` nonzero the lattice `Submodule R M` is nontrivial, and `IsCoatomic.exists_coatom` produces
the coatom.  Both instances are found by typeclass inference from `IsSemisimpleRing R`.

Nothing PCI-theoretic is involved: `LOG_000385` only shares properties with the Damiano rules
(`LOG_000382`/`LOG_000384`) incidentally.  The universe-restricted reading of `P_148` (see its docstring) is proved here in the
stronger direction — the argument works for `M` in any universe. -/
@[dart_ring_theorem]
theorem T_385 : P_5 R → P_148.left R ∧ P_148.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun S _ hS ↦ ?_)
  dsimp [P_5] at hS
  dsimp [P_148, RingProperty.left]
  intro M _ _ hnt
  exact IsCoatomic.exists_coatom (Submodule S M)

end DartLean
