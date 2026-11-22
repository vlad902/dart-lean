module

public import DartLean.Slop.Rings.R_142.RightIdeals
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Regular.RegularCountablyGenerated

@[expose] public section

namespace DartLean

/-! # `RING_000142` is right hereditary (Kaplansky)

`R_142 = B ⊗_ℚ B` with `B = R_93 = ℚ·1 ⊕ C`, `C = Soc(End_ℚ V)` the finite-rank endomorphisms of
`V = ℕ →₀ ℚ`.  Kaplansky, *On the dimension of modules and algebras X: A right hereditary ring
which is not left hereditary*, Nagoya Math. J. **13** (1958), 85–88, proves `A = R_142` is
right but not left hereditary.  The **left** half is `R_142.exists_not_projective_ideal` (`KaplanskyIdeal.lean`); the right half
is proved here from Kaplansky's four lemmas:

* Lemma 1 — a countably generated (left) ideal of a von Neumann regular ring is projective:
  `projective_of_span_range_of_vonNeumannRegular` / `forall_ideal_projective_op`
  (`DartLean/Slop/Regular/RegularCountablyGenerated.lean`);
* Lemma 2 — "every submodule countably generated" is closed under extensions:
  `CountablyGeneratedBelow.step` (`DartLean/Slop/Modules/CountablyGeneratedModule.lean`);
* Lemma 3 — every right ideal of `A` is countably generated:
  `R_142.countablyGeneratedSubmodules_R_142` (`RightIdeals.lean`);
* Lemma 4 — `A` is von Neumann regular: `R_142.isVonNeumannRegular_R_142` (`RightIdeals.lean`),
  also recorded as `P_14_R_142`.

The left global dimension (`= 2`) is in `Dimension.lean`. -/

/-- Cell-convention name for `DartLean.P_70_right_R_142` (`[not_]P_<m>[_left|_right]_R_<n>`), so the
survey tooling sees DART's `PROP_000070` right cell. -/
@[dart_ring_property]
theorem P_70_right_R_142 : P_70.right R_142 := fun I =>
  forall_ideal_projective_op R_142.isVonNeumannRegular_R_142
    R_142.countablyGeneratedSubmodules_R_142 I

end DartLean
