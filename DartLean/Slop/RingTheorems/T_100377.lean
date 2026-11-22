module

public import DartLean.Slop.Localization.OreStructureTheorems
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100377` — a right principal ideal ring that is left Noetherian is Ore on both sides

**Citation** (`T_100377/CITE.yaml`, `PUB.yaml`): A. W. Goldie, *Non-commutative principal ideal
rings*, Arch. Math. 13 (1962) 213–221, Theorem C and its Corollary (p. 221): a left Noetherian
ring in which every right ideal is principal is a finite direct sum of prime rings and Artinian
primary rings, and has a classical right quotient ring.

**Proof** (`OreStructureTheorems.lean`, in `S = Rᵐᵒᵖ`).  Instead of the direct sum decomposition
we prove what the Ore conditions need: with `0 = Q₁ ∩ ⋯ ∩ Q_m` an irredundant decomposition into
irreducible two-sided ideals, each `Qᵢ` is primary with prime radical `Wᵢ` (Goldie 3.4, 3.5),
the `Wᵢ` are pairwise incomparable (corollary to Goldie 3.2), and an element regular modulo the
prime radical `N = ⋂ Wᵢ` is regular modulo each `Wᵢ` and hence (Goldie 3.1, 3.5) cancellable
modulo each `Qᵢ`; so `C(N) ⊆ C(0)`.  Small's theorem (reduced rank, `ReducedRankNilpotent.lean`)
then gives the Ore condition on each side.  Goldie's Corollary is about the right quotient ring;
the left Ore half also uses the left Noetherian hypothesis through the reduced rank of `R`.

**Statement vs. entry.** Same as the entry. -/

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_100377 :
    P_66.right R ∧ P_64.left R → P_94.left R ∧ P_94.right R :=
  fun ⟨h66, h64⟩ => PIROre.P_94_left_right_of_rightPIR h66 h64

end DartLean
