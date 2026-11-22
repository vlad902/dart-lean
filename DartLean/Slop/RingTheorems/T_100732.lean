module

public import DartLean.RingProperties.P_24.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.Excellence.JTwoDimOne
public import DartLean.Slop.Radicals.SemilocalRefutations
public import Mathlib.RingTheory.KrullDimension.PID

@[expose] public section

universe u

namespace DartLean

/-! # `T_100732` — a commutative semilocal principal ideal ring is J-2

**Proof.**  A commutative principal ideal ring is Noetherian and has Krull dimension `≤ 1`
(`IsPrincipalIdealRing.krullDimLE_one`: each `R ⧸ P` is a PID).  A semilocal Noetherian ring of
dimension `≤ 1` is J-2 (Stacks [07PJ](https://stacks.math.columbia.edu/tag/07PJ) item (4), in
the semilocal form proved as `isJ2_of_krullDimLE_one_of_finite_isMaximal`; this is `T_100066`_le_one`).

**Citation.**  Stacks 07PJ, as for T_100066 (`T_100066/CITE.yaml`); the PIR step is Krull's principal
ideal theorem / the PID case.

Semilocality cannot be dropped: DaRT's `RING_000194` is a PID that is not J-2.  Not an iff: a
semilocal one-dimensional Noetherian domain that is not a PID (e.g. `k⟦t², t³⟧`) is J-2. -/

variable {R : Type u} [Ring R]

/-- **T_100732** (`T_100732/LOG.yaml`): *commutative ∧ semilocal ∧ principal ideal ring (left) ⟹
J-2.* -/
@[dart_ring_theorem]
theorem T_100732 : P_1 R ∧ P_24 R ∧ P_66.left R → P_134 R := by
  rintro ⟨h1, hsl, hpir⟩
  have hc : IsMulCommutative R := h1
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsPrincipalIdealRing R := hpir
  have hmax : {I : Ideal R | I.IsMaximal}.Finite := by
    by_contra hinf
    exact SemilocalRefute.not_P_24_of_infinite_maximal hinf hsl
  exact ⟨hc, isJ2_of_krullDimLE_one_of_finite_isMaximal R hmax⟩

end DartLean
