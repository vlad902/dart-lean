module

public import DartLean.Slop.Matrix.CompressibleRules
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- **Left-handed core of `T_100401`**: a left Bezout ring with ACC on principal left ideals is
compressible.  Such a ring is a left principal ideal ring
(`isNoetherianRing_of_isBezout_of_wellFoundedGT`), and every left principal ideal ring is
compressible (`p144_of_isPrincipalIdealRing`). -/
theorem T_100401_left : P_67.left R ∧ P_88.left R → P_144 R := by
  rintro ⟨hbez, hacc⟩
  have : IsBezout R := hbez
  have : IsNoetherianRing R := isNoetherianRing_of_isBezout_of_wellFoundedGT hacc
  exact p144_of_isPrincipalIdealRing

/-- *"ring is Bezout on the right AND ring is ACC principal on the right `===>` ring is
compressible."*

**Citation.**  No published source for the rule was found (`citation: []`).

**Proof** (left-handed, `p144_of_isPrincipalIdealRing` in `DartLean/Slop/Matrix/CompressibleRules.lean`;
the right-handed rule is the left one at `Rᵐᵒᵖ`, and `P_144` is symmetric).  Bezout + ACCP makes
`R` a principal ideal ring, so Noetherian.  For an idempotent `e`, `T = ReR = Ra` and `Ra = Ra²`;
Fitting's lemma for `x ↦ x a` gives `n` with `R = l(aⁿ) ⊕ Raⁿ`, whence an idempotent `ε ∈ T` with
`T = Rε` and `eε = e`.  Two-sidedness of `T` gives `εR(1-ε) = 0`; writing `R(1-ε)R = Rx` and using
Dedekind-finiteness of a Noetherian ring (`IsDedekindFiniteMonoid.mul_eq_one_symm`) gives
`(1-ε)Rε = 0`, so `ε` is central.  The Morita step `cornerCenter_eq_centerCorner_of_sum` (with
`u = ε`) then gives `Z(eRe) = e Z(R) e`.

**Over the entry.**  Same statement; the mirror (`T_100401_left`) is also proved, matching
`symmetric: false`.  The proof shows every one-sided principal ideal ring is compressible. -/
@[dart_ring_theorem]
theorem T_100401 : P_67.right R ∧ P_88.right R → P_144 R := fun h =>
  (SymmetricRingProperty.symmetric_iff R P_144).mpr (T_100401_left (R := Rᵐᵒᵖ) h)

end DartLean
