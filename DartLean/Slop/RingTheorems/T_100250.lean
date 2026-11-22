module

public import DartLean.Slop.Modules.FlatKernelNoncomm
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.RingProperties.P_71.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100250` — left coherent with weak global dimension `≤ 1` ⟹ left semihereditary

**Citation** (`T_100250/CITE.yaml`): D. G. Jones, *Flatness and f-projectivity of torsion-free
modules and injective modules*, in P. J. Fleury (ed.), *Advances in Non-Commutative Ring
Theory*, LNM 951, Springer (1982), proof of Theorem 2.3 (citing S. U. Chase, *Direct products of
modules*, Trans. AMS 97 (1960), Theorem 4.1).

**Proof.** A finitely generated left ideal `I` is finitely presented (left coherent) and flat
(weak global dimension `≤ 1`: `isFlat_ideal_of_weakGlobalDim_le_one`), and a finitely presented
flat module is projective (`projective_of_isFlat_of_finitePresentation`).

**Statement vs. entry.** Same as the entry; `T_100250_le` states the DaRT atom `wgd = 1` as `≤ 1` (which also
covers the semisimple/von Neumann regular case). In fact *every* left ideal is flat here, and the
proof shows more generally that f.g. flat left ideals of a left coherent ring are projective. -/

variable {R : Type u} [Ring R]

/-- **T_100250**: *left coherent ∧ weak global dimension `≤ 1` ⟹ left semihereditary.* -/
theorem T_100250_le : P_87.left R ∧ weakGlobalDim R ≤ 1 → P_71.left R := by
  rintro ⟨hcoh, hw⟩ I hI
  have : Module.FinitePresentation R I := hcoh I hI
  exact projective_of_isFlat_of_finitePresentation (isFlat_ideal_of_weakGlobalDim_le_one hw I)

/-- **T_100250** (`T_100250/LOG.yaml`), the row's exact value `1` of `T_100250_le`. -/
@[dart_ring_theorem]
theorem T_100250 : P_87.left R ∧ weakGlobalDim R = 1 → P_71.left R := fun ⟨h, hw⟩ =>
  T_100250_le ⟨h, hw.le⟩

end DartLean
