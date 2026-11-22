module

public import DartLean.RingProperties.P_76.Def
public import DartLean.Slop.RingProperties.P_105.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000072`: "ring is uniserial ring on the right ===> ring is uniform on the right".

Both `PROP_000076` (uniserial) and `PROP_000105` (uniform) are recorded by DART with
`symmetric = false` and both occurrences in this rule are on the *same* side ("on the right"),
so per this repo's left-handed convention the rule is formalized as
`P_76.left R → P_105.left R`. The right-handed reading DART literally states is the
instantiation of this theorem at `R := Rᵐᵒᵖ` (`.right S` is by definition `.left Sᵐᵒᵖ`).

Mathematically the implication is immediate: if the (left) ideals of `R` are linearly ordered
and `I`, `J` are nonzero, then `I ⊓ J` is whichever of `I`, `J` is smaller, hence nonzero.
So every nonzero ideal is essential, i.e. `R` is uniform over itself.

**Extra hypothesis: `[Nontrivial R]`.** DART's rule as stated needs it and doesn't mention it.
`P_76` (the ideals are linearly ordered) is satisfied *vacuously* by the zero ring — its ideal
lattice is a singleton — whereas `P_105` bundles `Nontrivial R`, because a uniform module is by
definition nonzero (the zero module satisfies the pairwise-intersection condition vacuously but
is not uniform). So the zero ring is a genuine counterexample to the unrestricted implication
under these two formalizations. DART carries no zero-ring example, so this is a boundary case
its data never exercises rather than a substantive error; still, the implication is only true
for nonzero rings. -/
@[dart_ring_theorem]
theorem T_72 [Nontrivial R] : P_76.left R → P_105.left R := by
  dsimp [P_76, P_105]
  intro hchain
  refine ⟨inferInstance, fun I J hI hJ hIJ => ?_⟩
  rcases hchain I J with hle | hle
  · exact hI (le_bot_iff.mp (hIJ ▸ le_inf le_rfl hle))
  · exact hJ (le_bot_iff.mp (hIJ ▸ le_inf hle le_rfl))

end DartLean
