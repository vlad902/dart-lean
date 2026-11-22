module

public import DartLean.Slop.Rings.R_63.Socle
public import DartLean.Slop.Rings.R_63.Def
public import DartLean.Slop.CommutativeAlgebra.IntJacobson
public import DartLean.Slop.Rings.R_63.ToInt
public import DartLean.Slop.Rings.R_63.RegularLocus
public import DartLean.RingProperties.P_149.Def
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.RingTheorems.T_581
public import DartLean.Slop.Radicals.SemilocalRefutations
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.Idealization.TrivialExtensionBezout

@[expose] public section

/-! # `R_63`: ring-property facts

Proofs of `P_m` facts about `R_63` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000063` (finitely cogenerated, not semilocal) is not semilocal

`R_63 = ℤ ⋉ ℤ(2^∞)` is a trivial square-zero extension of `ℤ`, so `x ∈ J(R_63) ↔ x.fst ∈ J(ℤ) = ⊥`
(`TrivSqZeroExt.mem_jacobson_iff`): `J(R_63)` is exactly the kernel of the projection
`R_63 ↠ ℤ`, and `ℤ` is not Artinian. -/

/-- `PROP_000024` (semilocal) fails for `RING_000063`. -/
@[dart_ring_property]
theorem not_P_24_R_63 : ¬ P_24 R_63.{u} := by
  change ¬ P_24 (TrivSqZeroExt ℤ Pru2.PruferTwo.{u})
  refine SemilocalRefute.not_P_24_of_surjective (TrivSqZeroExt.fstRingHom ℤ Pru2.PruferTwo.{u})
    (fun n => ⟨TrivSqZeroExt.inl n, by simp⟩) ?_ SemilocalRefute.not_isArtinianRing_int
  intro x hx
  have h := TrivSqZeroExt.mem_jacobson_iff.mp hx
  rw [jacobson_int_eq_bot, Ideal.mem_bot] at h
  rw [RingHom.mem_ker, TrivSqZeroExt.fstRingHom_apply]
  exact h

end

section

universe u


/-! ### `RING_000063` is Bézout (`PROP_000067`, recorded **true**)

DART: *"can be shown `(a,b)R = (a,0)R ⊇ (0, ℤ_{2^∞})` when `a ≠ 0`, then it is easy to see
2-generated ideals are principal."*

`DartLean/Slop/Idealization/TrivialExtensionBezout.lean` proves this for `T(ℤ, M)` with `M` divisible and
uniserial; `ℤ(2^∞)` is both (`Pru2.PruferTwo.divisible`, `Pru2.PruferTwo.cyclic_comparable`). -/

theorem isBezout_R_63 : IsBezout (TrivSqZeroExt ℤ Pru2.PruferTwo.{u}) :=
  TrivInt.isBezout_trivSqZeroExt Pru2.PruferTwo.divisible Pru2.PruferTwo.cyclic_comparable

@[dart_ring_property]
theorem P_67_left_R_63 : P_67.left R_63.{u} := isBezout_R_63

@[dart_ring_property]
theorem P_67_right_R_63 : P_67.right R_63.{u} :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_67_left_R_63

end

section

universe u


/-! ### `RING_000063` has a simple socle (`PROP_000098`, recorded **true** on the right)

DART: *"if `P` is the subgroup of `ℤ_{p^∞}` of order `p`, then `{0} × P` is simple and
essential."*  `DartLean/Slop/Rings/R_63/Socle.lean` proves that `{0} × P = R ∙ (0, e 1)` is the
**minimum** nonzero ideal, and `P_98_of_isLeast` reads off simplicity of the socle.  `R_63` is
commutative, so the left and right cells agree. -/

@[dart_ring_property]
theorem P_98_left_R_63 : P_98.left R_63.{u} :=
  P_98_of_isLeast _ R_63T.socleGen_ne_bot R_63T.socleGen_le

@[dart_ring_property]
theorem P_98_right_R_63 : P_98.right R_63.{u} :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_98_left_R_63

end

section

universe u


/-! ### `RING_000063` has an essential socle (`PROP_000101`, recorded **true** on the right)

Same computation as `P_98.lean`: `R ∙ (0, e 1)` is the *minimum* nonzero ideal of `R_63`, so it
is contained in — hence meets — every nonzero ideal. -/

@[dart_ring_property]
theorem P_101_left_R_63 : P_101.left R_63.{u} :=
  P_101_of_isLeast _ R_63T.socleGen_ne_bot R_63T.socleGen_le

@[dart_ring_property]
theorem P_101_right_R_63 : P_101.right R_63.{u} :=
  RingProperty.right_of_isMulCommutative CommMagma.to_isCommutative P_101_left_R_63

end

section

/-- **`RING_000063` is a Jacobson ring** (`PROP_000125`): the square-zero ideal `0 ⋉ ℤ(2^∞)` is
nil and the quotient `ℤ` is Jacobson, so `NilKernel.P_125_trivSqZeroExt` applies. -/
@[dart_ring_property]
theorem P_125_R_63 : P_125 R_63.{u} := by
  exact NilKernel.P_125_trivSqZeroExt (D := ℤ) (M := Pru2.PruferTwo.{u})

end

section

universe u


/-- **`RING_000063` is universally Japanese** (`PROP_000139`): a finite-type `R_63`-domain kills
the nil ideal `0 ⋉ ℤ(2^∞)`, so it is a finite-type `ℤ`-domain, and `ℤ` is universally Japanese
(Nagata; "UJmin", `NilKernel.P_139_of_surjective_of_ker_le_nilradical`). -/
@[dart_ring_property]
theorem P_139_R_63 : P_139 R_63.{u} :=
  NilKernel.P_139_of_surjective_of_ker_le_nilradical _ R_63.toZU_surjective
    R_63.ker_toZU_le_nilradical R_63.P_139_ZU

end

section

universe u


/-- **`RING_000063` is J-1** (`PROP_000141`): its regular locus is the basic open `D((2, 0))`
(`R_63.regularLocus_eq`): `T_(p) = ℤ_(p)` for `p` odd, `T_(0) = ℚ`, while `T_(2)` is not
reduced. -/
@[dart_ring_property]
theorem P_141_R_63 : P_141 R_63.{u} := by
  refine ⟨inferInstance, ?_⟩
  change IsOpen (regularLocus (TrivSqZeroExt ℤ Pru2.PruferTwo.{u}))
  rw [R_63.regularLocus_eq]
  exact (PrimeSpectrum.basicOpen _).isOpen

end

section

universe u


/-- DART records `PROP_000149` (countable) as **true** for `RING_000063`, the trivial extension
`T(ℤ, ℤ(2^∞))`: as a set it is `ℤ × (ℚ ⧸ ℤ_(2))`, a product of two countable groups. -/
@[dart_ring_property]
theorem P_149_R_63 : P_149 R_63.{u} := by
  dsimp [P_149, R_63]
  have h1 : Countable Pru2.Pru := Quotient.countable
  have h2 : Countable Pru2.PruferTwo.{u} := inferInstanceAs (Countable (ULift Pru2.Pru))
  exact inferInstanceAs (Countable (ℤ × Pru2.PruferTwo.{u}))

end

section

universe u


/-- `R_63 = T(ℤ, ℤ(2^∞))` is subdirectly irreducible, in every universe: essential simple socle
(`P_101`, `P_98`) via `LOG_581`. -/
@[dart_ring_property]
theorem P_178_R_63 : P_178 R_63.{u} := T_581 ⟨P_101_left_R_63, P_98_left_R_63⟩

/-- A unit of `R_63` has a unit first coordinate. -/
theorem R_63_not_isUnit_of_fst {x : R_63.{u}}
    (hx : ¬ IsUnit (TrivSqZeroExt.fst (x : TrivSqZeroExt ℤ Pru2.PruferTwo.{u}))) : ¬ IsUnit x :=
  fun h => hx (h.map (TrivSqZeroExt.fstHom ℤ ℤ Pru2.PruferTwo.{u}).toRingHom)

theorem R_63_not_isUnit_two : ¬ IsUnit (2 : R_63.{u}) :=
  R_63_not_isUnit_of_fst (by
    change ¬ IsUnit (2 : ℤ)
    rw [Int.isUnit_iff]; norm_num)

theorem R_63_not_isUnit_three : ¬ IsUnit (3 : R_63.{u}) :=
  R_63_not_isUnit_of_fst (by
    change ¬ IsUnit (3 : ℤ)
    rw [Int.isUnit_iff]; norm_num)

end

end DartLean
