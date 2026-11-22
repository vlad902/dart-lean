module

public import DartLean.Slop.OreExtension.DifferentialPolynomialDegree
public import DartLean.Slop.Socle.ModuleSocle
public import DartLean.Slop.Socle.Socle
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

namespace DartLean

universe u

/-! # The socle of a differential polynomial ring over a simple ring

Two things, one general and one specific.

## General: a left-regular element of the socle forces semisimplicity

`isSemisimpleRing_of_mem_socle`: if `f ∈ socle R` and nothing kills `f` on the left
(`g * f = 0 → g = 0`), then `R` is a semisimple ring.  Indeed `g ↦ g * f` is an injective
`R`-linear map `R → socle R`, and `socle R` is a semisimple module
(`DartLean.isSemisimpleModule_socle`), so `R` is a semisimple left module over itself.

This is the standard "a faithful cyclic submodule of the socle is everything" step, and it is
what makes the socle of a ring with a well-behaved degree function computable without any
simplicity hypothesis on the ring itself.

## Specific: `socle k[x; d] = 0` for `k` simple

`k[x; d]` is never semisimple (`DiffPoly.not_isSemisimpleRing`: `R ⊋ Rx ⊋ Rx² ⊋ ⋯`).  On the
other hand the socle is a *two-sided* ideal (`DartLean.socle_isTwoSided`), so if it were nonzero
it would — `k` being simple — contain a **monic** element `f`
(`DiffPoly.exists_monic_of_twoSided`), and a monic element is regular on both sides.  The general
lemma above then makes `k[x; d]` semisimple: contradiction.  Both handednesses come out, since
`IsSemisimpleRing Rᵐᵒᵖ ↔ IsSemisimpleRing R`.

This settles DaRT's `RING_000028 × PROP_000100` on both sides
(`socle_eq_bot`, `socle_op_eq_bot`) **without Amitsur's simplicity theorem for `k[x; d]`**,
which DaRT's own reason ("the socle can only be `0` or the whole ring, but the ring is not
semisimple") goes through: the argument here replaces "the socle is `0` or `R`" by "the socle
contains a monic element, hence a left- and right-regular one".
-/

/-! ### The general lemma -/

/-- If the socle contains an element that is not killed on the left, the ring is semisimple:
`g ↦ g * f` embeds `R` into `socle R`, which is a semisimple module. -/
theorem isSemisimpleRing_of_mem_socle {R : Type u} [Ring R] {f : R} (hf : f ∈ Ring.socle R)
    (hinj : ∀ g : R, g * f = 0 → g = 0) : IsSemisimpleRing R := by
  have hmem : ∀ g : R, g * f ∈ Ring.socle R := by
    intro g
    rw [← smul_eq_mul]
    exact (Ring.socle R).smul_mem g hf
  let ψ : R →ₗ[R] R :=
    { toFun := fun g => g * f
      map_add' := fun a b => add_mul a b f
      map_smul' := fun r g => by
        simp only [smul_eq_mul, RingHom.id_apply, mul_assoc] }
  let φ : R →ₗ[R] ↥(Ring.socle R) := LinearMap.codRestrict (Ring.socle R) ψ hmem
  have hφinj : Function.Injective φ := by
    intro a b hab
    have hv : a * f = b * f := congrArg Subtype.val hab
    have hz : (a - b) * f = 0 := by rw [sub_mul, hv, sub_self]
    exact sub_eq_zero.1 (hinj _ hz)
  exact IsSemisimpleModule.of_injective φ hφinj

/-! ### `socle k[x; d] = 0` -/

namespace DiffPoly

variable {k : Type u} [Ring k] [IsSimpleRing k] [Nontrivial k]

/-- **The left socle of `k[x; d]` is zero** for every simple coefficient ring `k` and every
derivation `d`. -/
theorem socle_eq_bot (d : RingDerivation k) : Ring.socle (DiffPoly d) = ⊥ := by
  by_contra hne
  obtain ⟨a, haS, hane⟩ := Submodule.ne_bot_iff _ |>.1 hne
  obtain ⟨f, hfS, n, hmon⟩ :=
    exists_monic_of_twoSided (d := d) ((Ring.socle (DiffPoly d) : Set (DiffPoly d)))
      (Ring.socle (DiffPoly d)).zero_mem
      (fun _ _ ha hb => (Ring.socle (DiffPoly d)).add_mem ha hb)
      (fun _ ha => (Ring.socle (DiffPoly d)).neg_mem ha)
      (fun r _ ha => by
        rw [← smul_eq_mul]
        exact (Ring.socle (DiffPoly d)).smul_mem r ha)
      (fun r _ ha => Ideal.IsTwoSided.mul_mem_of_left r ha)
      ⟨a, haS, hane⟩
  refine not_isSemisimpleRing d (isSemisimpleRing_of_mem_socle hfS fun g hg => ?_)
  by_contra hgne
  exact mul_ne_zero_of_monic_right hmon hgne hg

/-- **The right socle of `k[x; d]` is zero** — the socle of the opposite ring. -/
theorem socle_op_eq_bot (d : RingDerivation k) : Ring.socle (DiffPoly d)ᵐᵒᵖ = ⊥ := by
  by_contra hne
  obtain ⟨a, haS, hane⟩ := Submodule.ne_bot_iff _ |>.1 hne
  set S : Set (DiffPoly d) :=
    {g : DiffPoly d | MulOpposite.op g ∈ Ring.socle (DiffPoly d)ᵐᵒᵖ} with hS
  obtain ⟨f, hfS, n, hmon⟩ :=
    exists_monic_of_twoSided (d := d) S
      (by
        rw [hS]
        change MulOpposite.op (0 : DiffPoly d) ∈ Ring.socle (DiffPoly d)ᵐᵒᵖ
        rw [MulOpposite.op_zero]
        exact (Ring.socle (DiffPoly d)ᵐᵒᵖ).zero_mem)
      (fun x y hx hy => by
        change MulOpposite.op (x + y) ∈ Ring.socle (DiffPoly d)ᵐᵒᵖ
        rw [MulOpposite.op_add]
        exact (Ring.socle (DiffPoly d)ᵐᵒᵖ).add_mem hx hy)
      (fun x hx => by
        change MulOpposite.op (-x) ∈ Ring.socle (DiffPoly d)ᵐᵒᵖ
        rw [MulOpposite.op_neg]
        exact (Ring.socle (DiffPoly d)ᵐᵒᵖ).neg_mem hx)
      (fun r x hx => by
        change MulOpposite.op (r * x) ∈ Ring.socle (DiffPoly d)ᵐᵒᵖ
        rw [MulOpposite.op_mul]
        exact Ideal.IsTwoSided.mul_mem_of_left (MulOpposite.op r) hx)
      (fun r x hx => by
        change MulOpposite.op (x * r) ∈ Ring.socle (DiffPoly d)ᵐᵒᵖ
        rw [MulOpposite.op_mul, ← smul_eq_mul]
        exact (Ring.socle (DiffPoly d)ᵐᵒᵖ).smul_mem (MulOpposite.op r) hx)
      ⟨a.unop, by rwa [hS, Set.mem_ofPred_eq, MulOpposite.op_unop],
        fun hc => hane (by rw [← MulOpposite.op_unop a, hc, MulOpposite.op_zero])⟩
  have hop : IsSemisimpleRing (DiffPoly d)ᵐᵒᵖ := by
    refine isSemisimpleRing_of_mem_socle (f := MulOpposite.op f) hfS fun g hg => ?_
    have hg' : f * g.unop = 0 := by
      have := congrArg MulOpposite.unop hg
      rwa [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero] at this
    have : g.unop = 0 := by
      by_contra hc
      exact mul_ne_zero_of_monic_left hmon hc hg'
    rw [← MulOpposite.op_unop g, this, MulOpposite.op_zero]
  exact not_isSemisimpleRing d (isSemisimpleRing_mulOpposite_iff.1 hop)

end DiffPoly

end DartLean
