module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Rings.R_40.Def
public import DartLean.Slop.Idealization.TrivSqZeroExtLocal
public import DartLean.Slop.PI.PICommutatorSquare
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_76.Def
public import DartLean.Slop.Rings.R_40.BjorkMatrixPInjective

@[expose] public section

/-! # `R_40`: ring-property facts

Proofs of `P_m` facts about `R_40` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000023` (local) holds for `RING_000040`**: `R_40 = SkewSquareZero.Dual (R_40A prm)`
is a trivial square-zero extension of the field `R_40A prm`, hence local
(`instIsLocalRing_trivSqZeroExt`). -/
@[dart_ring_property]
theorem P_23_R_40 (prm : R_40.Param.{u}) : P_23 (R_40 prm) := by
  dsimp [P_23, R_40]
  exact instIsLocalRing_trivSqZeroExt (k := R_40A prm) (M := SkewSquareZero.Twist (R_40A prm))

end

section

/-! ### `RING_000040` is a PI ring (`PROP_000051`)

DART's reason, verbatim: *"satisfies `(xy-yx)^2`"*.  This holds for `R_40 prm =
SkewSquareZero.Dual (R_40A prm)` regardless of the twist `prm.s`: writing `x = pair a b`,
`y = pair c d` (`prm.k` a field, hence commutative), the commutator

  `x*y - y*x = pair (ac - ca) (s(a)d + bc - (s(c)b + da)) = pair 0 e`

has vanishing first coordinate (`ac = ca`), and squaring a `pair 0 e` always vanishes:
`pair 0 e * pair 0 e = pair (0 * 0) (s(0)e + e * 0) = pair 0 0 = 0`.  Fed to
`P51.P_51_of_comm_sq_zero`. -/

namespace R_40

open SkewSquareZero

theorem comm_sq_zero (prm : R_40.Param.{u}) (x y : R_40 prm) :
    (x * y - y * x) * (x * y - y * x) = 0 :=
  SkewSquareZero.comm_sq_zero x y

end R_40

/-- **`PROP_000051` (polynomial identity) holds for `RING_000040`**: it satisfies the identity
`(xy - yx)² = 0`, DART's `has_on_left = has_on_right = true` (`P_51` is a `SymmetricRingProperty`).
-/
@[dart_ring_property]
theorem P_51_R_40 (prm : R_40.Param.{u}) : P_51 (R_40 prm) :=
  P51.P_51_of_comm_sq_zero (R_40.comm_sq_zero prm)

end

section

/-! ## `R_40` is right but not left Artinian (`PROP_000063`)

DaRT records `PROP_000063` for `RING_000040` as `has_on_right = true` ("T.Y. Lam, *Lectures on
Modules and Rings*, p. 139") and `has_on_left = false` (derived from Logic 241).  Both cells are
proved here.

`R_40 prm = (k × k, (x,y)(x',y') = (xx', s(x)y' + yx')) = SkewSquareZero.Dual k`, whose opposite
is `k[x; s]/(x²)` (`DartLean/Slop/Idealization/SkewSquareZero.lean`).

* **right.**  `(R_40 prm)ᵐᵒᵖ ≅ k[x; s]/(x²)` has exactly three left ideals for any field and any
  twist (`SkewSquareZero.isArtinianRing_op_dual`), hence is Artinian.
* **left.**  The left ideals of `R_40 prm` are `⊤` together with the `s(k)`-subspaces of `k`, so
  the descending chain condition on them is exactly `[k : s(k)] < ∞`
  (`SkewSquareZero.isArtinianRing_dual_iff`) — and DaRT's defining hypothesis for this ring is
  that the index is *infinite*. -/

@[dart_ring_property]
theorem not_P_63_left_R_40 (prm : R_40.Param.{u}) : ¬ P_63.left (R_40 prm) := by
  intro h
  have hfd := SkewSquareZero.isArtinianRing_dual_iff.mp
    (show IsArtinianRing (SkewSquareZero.Dual (R_40A prm)) from h)
  rw [iterateAction_phi_eq] at hfd
  exact prm.infinite_index hfd

@[dart_ring_property]
theorem P_63_right_R_40 (prm : R_40.Param.{u}) : P_63.right (R_40 prm) :=
  SkewSquareZero.isArtinianRing_op_dual

end

section

/-! ## `R_40` is uniserial on the right only (`PROP_000076`)

DaRT records `PROP_000076` for `RING_000040` as `has_on_right = true` ("T.Y. Lam, *Lectures on
Modules and Rings*, p. 139") and `has_on_left = false` (derived from Logic 70).  Both cells are
proved here.

* **right.**  `(R_40 prm)ᵐᵒᵖ ≅ k[x; s]/(x²)` has exactly three left ideals, `0 ⊆ kx ⊆ R`
  (`SkewSquareZero.op_ideal_total`), so its ideal lattice is a chain.
* **left.**  The left ideals of `R_40 prm` are the `s(k)`-subspaces of `k` (plus `⊤`), and `s` is
  not onto here — its image has infinite index — so `s(k)·1` and `s(k)·v` for `v ∉ s(k)` are
  incomparable (`SkewSquareZero.not_dual_ideal_total`). -/

@[dart_ring_property]
theorem P_76_right_R_40 (prm : R_40.Param.{u}) : P_76.right (R_40 prm) :=
  SkewSquareZero.op_ideal_total

@[dart_ring_property]
theorem not_P_76_left_R_40 (prm : R_40.Param.{u}) : ¬ P_76.left (R_40 prm) := by
  intro h
  refine SkewSquareZero.not_dual_ideal_total ?_ h
  refine SkewSquareZero.not_surjective_of_not_finiteDimensional ?_
  rw [iterateAction_phi_eq]
  exact prm.infinite_index

end

section

/-! ## `R_40` is left principally injective (`PROP_000095`)

`R_40 prm` is `SkewSquareZero.Dual k` on the nose, which is left P-injective for any twist
(`SkewSquareZero.P_95_left_dual`, via the annihilator criterion `P_95_iff`).  Equivalently the
Björk ring `k[x; s]/(x²)` (`RING_000110`) is right P-injective — Nicholson–Yousif,
*Quasi-Frobenius Rings*, Cambridge Tracts in Math. 158 (2003), Example 5.2. -/

@[dart_ring_property]
theorem P_95_left_R_40 (prm : R_40.Param.{u}) : P_95.left (R_40 prm) :=
  SkewSquareZero.P_95_left_dual

/-- `M₂(R_40)` is not left P-injective (Nicholson–Yousif, op. cit., Example 5.37). -/
theorem not_P_95_left_matrix_R_40 (prm : R_40.Param.{u}) :
    ¬ P_95.left (Matrix (Fin 2) (Fin 2) (R_40 prm)) := by
  refine SkewSquareZero.not_P_95_left_matrix_dual ?_
  refine SkewSquareZero.not_surjective_of_not_finiteDimensional ?_
  rw [iterateAction_phi_eq]
  exact prm.infinite_index

end

end DartLean
