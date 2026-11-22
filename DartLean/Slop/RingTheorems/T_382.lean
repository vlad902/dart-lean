module

public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Injectivity.PCI
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.RingProperties.P_147.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000382`: *"ring is PCI ring on the right `===>` ring is Noetherian on the right AND
ring is V ring on the right AND ring is hereditary on the right."*

This is **Damiano's theorem** (R. F. Damiano, *A right PCI ring is right Noetherian*, Proc. Amer.
Math. Soc. 77 (1979) 11–14, Theorem 1), which settled Faith's PCI conjecture: a right PCI ring is
either semisimple Artinian, or a simple right hereditary right Noetherian right Ore V-domain.

**Sidedness.** `P_147` (PCI), `P_64` (Noetherian), `P_75` (V ring) and `P_70` (hereditary) all
carry DART side code `3` ("on the right"), mirrored consistently to `.left` per this repo's
left-handed convention.  All occurrences are mirrored uniformly, so this is the faithful mirror of
DART's rule; the un-mirrored original is this theorem at `Rᵐᵒᵖ`.

**Status.**  The Noetherian and hereditary conjuncts come from the classical input
`DartLean.Damiano.thm1` (Damiano Theorem 1, itself proved in `DartLean/Slop/Injectivity/PCI.lean`), and the
V-ring conjunct is proved from the PCI hypothesis alone
(`sInf_coatoms_eq_bot_of_isLeftPCIRing`, Faith *Rings and Things* 3.19A) — it does not use
`thm1`. -/
@[dart_ring_theorem]
theorem T_382 : P_147.left R → P_64.left R ∧ P_75.left R ∧ P_70.left R := by
  intro hpci
  refine ⟨?_, ?_, ?_⟩
  · -- DART "Noetherian on the right": Damiano Theorem 1.
    exact Damiano.isNoetherianRing_of_isLeftPCIRing hpci
  · -- DART "V ring on the right": proved outright, no classification needed.
    exact fun M _ _ => sInf_coatoms_eq_bot_of_isLeftPCIRing hpci M
  · -- DART "hereditary on the right" — the side Damiano Theorem 1 actually asserts.
    exact Damiano.projective_ideal_of_isLeftPCIRing hpci

end DartLean
