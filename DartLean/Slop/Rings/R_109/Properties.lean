module

public import DartLean.Slop.Rings.R_109.Def
public import DartLean.Slop.Rings.R_109.PCIProduct
public import DartLean.Slop.Rings.R_109.SkewLaurentQ2
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.RingProperties.P_27.Def
public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.ChainConditions.ArtinianDomain
public import DartLean.RingProperties.P_65.Def
public import DartLean.Slop.OreExtension.SkewLaurentRightDiv

@[expose] public section

/-! # `R_109`: ring-property facts

Proofs of `P_m` facts about `R_109` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

universe u

/-! ### `RING_000109` (Cozzens' simple V-domain) does not have stable range 1 (`PROP_000027`)

`SkewLaurent.not_isStableRange1`: in `k[t, t⁻¹; σ]` with
`α ∉ {0, 1}`, the class of `1 + t` generates `R/R(t² − α)` but is not the class of a unit (a
monomial `c tᵐ` is congruent to `e·1` or `e·t`).  `F̄₂` is algebraically closed, hence infinite,
so such an `α` exists. -/

/-- **`RING_000109` lacks stable range 1** (`PROP_000027`). -/
@[dart_ring_property]
theorem not_P_27_R_109 : ¬ P_27 R_109.{u} := by
  classical
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset CozzensField.{u})
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
  exact SkewLaurent.not_isStableRange1 (k := CozzensField.{u}) α hα.1 hα.2

end

section

/-! ### `RING_000109` is **not** Artinian, on either side (`PROP_000063` LACKS)

A left Artinian domain is a division ring (`isUnit_of_isArtinianRing_of_isDomain`, the
noncommutative form of `IsArtinianRing.isField_of_isDomain`), and `R_109 = 𝔽̄₂[t, t⁻¹; ρ]` is a
domain with an explicit nonzero non-unit: `gen 1 = t − 1`, which has width `1` while every unit
of a skew Laurent ring is a monomial and so has width `0`
(`SkewLaurent.not_isUnit_gen_one`).

The same argument applies verbatim to `R_109ᵐᵒᵖ`, which is again a domain and in which
`op (t − 1)` is again a nonzero non-unit — so DART's *right* Artinian boolean is false too. -/

theorem R_109_gen_one_ne_zero : (SkewLaurent.gen (1 : CozzensField.{u}) : R_109.{u}) ≠ 0 :=
  SkewLaurent.gen_ne_zero 1

theorem R_109_not_isUnit_gen_one :
    ¬ IsUnit (SkewLaurent.gen (1 : CozzensField.{u}) : R_109.{u}) :=
  SkewLaurent.not_isUnit_gen_one

/-- **`RING_000109` is not left Artinian.** -/
@[dart_ring_property]
theorem not_P_63_left_R_109 : ¬ P_63.left R_109.{u} :=
  not_isArtinianRing_of_isDomain R_109_gen_one_ne_zero R_109_not_isUnit_gen_one

/-- **`RING_000109` is not right Artinian.** -/
@[dart_ring_property]
theorem not_P_63_right_R_109 : ¬ P_63.right R_109.{u} :=
  not_isArtinianRing_of_isDomain
    (x := MulOpposite.op (SkewLaurent.gen (1 : CozzensField.{u}) : R_109.{u}))
    (fun h => R_109_gen_one_ne_zero (MulOpposite.op_injective (h.trans MulOpposite.op_zero.symm)))
    (fun h => R_109_not_isUnit_gen_one (isUnit_op.mp h))

end

section

/-- **`RING_000109` is a left principal ideal domain** (`PROP_000065`, left).

`R_109 = 𝔽̄₂[t, t⁻¹; ρ]` is a domain (`SkewLaurent.instIsDomain`, from the degree/order
additivity of the twisted Laurent multiplication) and every *left* ideal is principal by the
left division algorithm `SkewLaurent.exists_leftDiv` with `width` as the Euclidean size. -/
@[dart_ring_property]
theorem P_65_left_R_109 : P_65.left R_109.{u} :=
  ⟨inferInstanceAs (IsDomain (SkewLaurent CozzensField.{u})),
   inferInstanceAs (IsPrincipalIdealRing (SkewLaurent CozzensField.{u}))⟩

/-- **`RING_000109` is a right principal ideal domain** (`PROP_000065`, right).

`P_65.right R = IsDomain Rᵐᵒᵖ ∧ IsPrincipalIdealRing Rᵐᵒᵖ`, i.e. literally "every *right* ideal is
principal".  The right division algorithm `SkewLaurent.exists_rightDiv`
(`DartLean/Slop/OreExtension/SkewLaurentRightDiv.lean`) supplies the second conjunct. -/
@[dart_ring_property]
theorem P_65_right_R_109 : P_65.right R_109.{u} :=
  ⟨inferInstanceAs (IsDomain (SkewLaurent CozzensField.{u})ᵐᵒᵖ),
   inferInstanceAs (IsPrincipalIdealRing (SkewLaurent CozzensField.{u})ᵐᵒᵖ)⟩

end

section

universe u

/-- **`RING_000109` (Cozzens' simple V-domain) is a left PCI ring.**

DART records `PROP_000147` (PCI) true for `RING_000109` on both sides.  The proof runs entirely
through `DartLean/Slop/OreExtension/SkewLaurent.lean`:

* `L = 𝔽̄₂[t, t⁻¹; ρ]` is a domain and a **left principal ideal ring** (`width`-Euclidean, with
  the two-sided reduction that a Laurent — as opposed to polynomial — ring requires);
* the proper cyclic modules are the `L ⧸ L f` with `f ≠ 0`, and they are **divisible** by
  induction on `width f`: an additive polynomial `∑ aⱼ X^(2ʲ)` with `a₀ ≠ 0 ≠ aₙ` has a nonzero
  root `c` over the algebraically closed field `𝔽̄₂` (`R_109.additiveRoot`), which splits off a
  right factor `t - c`, and `L ⧸ L(t - c) ≅ 𝔽̄₂` is divisible because *every* additive polynomial
  is surjective on `𝔽̄₂` (`R_109.additiveSurjective`);
* divisible + left PID ⟹ injective, by Baer's criterion.

Cozzens–Faith, *Simple Noetherian Rings*, Cambridge Tracts 69 (1975), Example 5.22, p. 95
(Theorem 5.21\* for the V-ring property). -/
@[dart_ring_property]
theorem P_147_left_R_109 : P_147.left R_109.{u} :=
  SkewLaurent.forall_proper_cyclic_injective R_109.additiveSurjective R_109.additiveRoot

/-- **`RING_000109` is not left self-injective.**  It is a domain that is not a division ring:
`t - 1` has `width 1`, and the units of a skew Laurent ring are exactly the `width 0` elements. -/
theorem not_baer_R_109 : ¬ Module.Baer R_109.{u} R_109.{u} := SkewLaurent.not_baer_self

/-- A two-element index type in `Type u`. -/
abbrev TwoIndex : Type u := ULift.{u} Bool

/-- **`RING_000109 × RING_000109` is not PCI**, even though each factor is.  This is the witness
that finite products do not preserve `PROP_000147`. -/
theorem not_P_147_pi_R_109 : ¬ P_147.left (TwoIndex.{u} → R_109.{u}) :=
  not_P_147_pi (i₀ := ULift.up false) (i₁ := ULift.up true) (by simp) not_baer_R_109

namespace SkewLaurent

open Multiplicative SkewMonoidAlgebra

variable {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℤ) k]

/-- `a ↦ op a`, a ring map `k → (k[t, t⁻¹; σ])ᵐᵒᵖ` (`k` is commutative). -/
noncomputable def opCc : k →+* (SkewLaurent k)ᵐᵒᵖ where
  toFun a := MulOpposite.op (Cc a)
  map_one' := by rw [Cc_one]; rfl
  map_mul' a b := by
    rw [← MulOpposite.op_mul, Cc_mul_Cc, mul_comm]
  map_zero' := by rw [Cc_zero]; rfl
  map_add' a b := by
    rw [← MulOpposite.op_add]
    congr 1
    rw [Cc_def, Cc_def, Cc_def, single_add]

/-- `tⁿ ↦ op (t⁻ⁿ)`, a monoid map `ℤ → (k[t, t⁻¹; σ])ᵐᵒᵖ`. -/
noncomputable def opT : Multiplicative ℤ →* (SkewLaurent k)ᵐᵒᵖ where
  toFun n := MulOpposite.op (T (-(toAdd n)))
  map_one' := by simp
  map_mul' m n := by
    rw [← MulOpposite.op_mul, T_mul_T, toAdd_mul]
    congr 2
    ring

/-- **`t ↦ t⁻¹` is an anti-homomorphism of `k[t, t⁻¹; σ]`**: `a tⁿ ↦ t⁻ⁿ a`. -/
noncomputable def opHom : SkewLaurent k →+* (SkewLaurent k)ᵐᵒᵖ :=
  liftNCRingHom opCc opT fun {x y} => by
    change MulOpposite.op (Cc (y • x)) * MulOpposite.op (T (-(toAdd y)))
      = MulOpposite.op (T (-(toAdd y))) * MulOpposite.op (Cc x)
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, T_mul_Cc]
    congr 2
    change Cc (sg (-(toAdd y)) (sg (toAdd y) x)) = Cc x
    rw [← sg_add, neg_add_cancel, sg_zero]

theorem opHom_single (n : Multiplicative ℤ) (a : k) :
    (opHom (single n a : SkewLaurent k)).unop
      = single (ofAdd (-(toAdd n))) (sg (-(toAdd n)) a) := by
  have h : opHom (single n a : SkewLaurent k) = opCc a * opT n := liftNC_single _ _ _ _
  rw [h]
  change T (-(toAdd n)) * Cc a = _
  rw [T_mul_Cc, ← single_eq_Cc_mul_T]

theorem opHom_unop_involutive (f : SkewLaurent k) :
    (opHom (opHom f).unop).unop = f := by
  let F : SkewLaurent k →+ SkewLaurent k :=
    (MulOpposite.opAddEquiv.symm.toAddMonoidHom.comp opHom.toAddMonoidHom).comp
      (MulOpposite.opAddEquiv.symm.toAddMonoidHom.comp opHom.toAddMonoidHom)
  have hF : F = AddMonoidHom.id _ := by
    refine SkewMonoidAlgebra.addHom_ext fun n a => ?_
    change (opHom (opHom (single n a : SkewLaurent k)).unop).unop = single n a
    rw [opHom_single, opHom_single, toAdd_ofAdd, neg_neg, ← sg_add, add_neg_cancel, sg_zero,
      ofAdd_toAdd]
  exact DFunLike.congr_fun hF f

/-- **`k[t, t⁻¹; σ] ≅ k[t, t⁻¹; σ]ᵐᵒᵖ`**, via `a tⁿ ↦ t⁻ⁿ a`. -/
noncomputable def opEquiv : SkewLaurent k ≃+* (SkewLaurent k)ᵐᵒᵖ :=
  RingEquiv.ofBijective opHom
    ⟨fun f g h => by
        rw [← opHom_unop_involutive f, ← opHom_unop_involutive g, h],
      fun g => ⟨(opHom g.unop).unop, by
        apply MulOpposite.unop_injective
        exact opHom_unop_involutive g.unop⟩⟩

end SkewLaurent

/-- **`RING_000109` is a right PCI ring**: it is isomorphic to its opposite
(`SkewLaurent.opEquiv`, `t ↦ t⁻¹`), so this is `P_147_left_R_109`. -/
@[dart_ring_property]
theorem P_147_right_R_109 : P_147.right R_109.{u} :=
  P_147.well_defined (SkewLaurent.opEquiv (k := CozzensField.{u})) P_147_left_R_109

end

section

/-! ### `RING_000109` (Cozzens' simple V-domain) is involutive (`PROP_000163`)

`R = F̄₂[t, t⁻¹; ρ]` with `t a = ρ(a) t`.  In `Rᵐᵒᵖ` put `T = t⁻¹`; then `a ↦ a`, `t ↦ t⁻¹`
extends (universal property of the skew monoid algebra) to an anti-endomorphism
`a tⁿ ↦ t⁻ⁿ a`, which squares to the identity (`SkewLaurent.starRing_skewlaurentq2`; any field with any
`ℤ`-action). -/

/-- **`RING_000109` is involutive** (`PROP_000163`). -/
@[dart_ring_property]
theorem P_163_R_109 : P_163 R_109 :=
  ⟨(SkewLaurent.starRing_skewlaurentq2 : StarRing (SkewLaurent CozzensField))⟩

end

end DartLean
