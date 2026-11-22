module

public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.RingProperties.P_120.Def
public import Mathlib.RingTheory.AdicCompletion.Noetherian

@[expose] public section

universe u

namespace DartLean

/-! # `T_100239` — a Noetherian analytically unramified local ring is reduced

**Citation** (`T_100239/CITE.yaml`): The Stacks Project, Algebra, Lemma 10.162.10(1)
([032Y](https://stacks.math.columbia.edu/tag/032Y)): a Noetherian local ring with reduced
completion is reduced.

**Statement vs entry:** same row.  Only left Noetherian is used in the proof (for a commutative
ring the sides coincide), and the `local` hypothesis is redundant (`P_120` contains it); the
row is kept as stated.

**Proof.** Krull's intersection theorem makes a Noetherian local ring `𝔪`-adically Hausdorff,
so `R → R̂` is injective, and a subring of a reduced ring is reduced. -/

variable {R : Type u} [Ring R]

/-- **T_100239**: Noetherian (both sides) ∧ local ∧ analytically unramified ⟹ reduced. -/
@[dart_ring_theorem]
theorem T_100239 : (P_64.left R ∧ P_64.right R) ∧ P_23 R ∧ P_120 R → P_10 R := by
  rintro ⟨⟨hnoeth, -⟩, -, hcomm, hloc, hred⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := hnoeth
  exact isReduced_of_injective (algebraMap R (AdicCompletion (IsLocalRing.maximalIdeal R) R))
    (AdicCompletion.of_injective _ _)

end DartLean
