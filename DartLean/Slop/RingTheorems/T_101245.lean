module

public import DartLean.Slop.Injectivity.SPRRegularSelfInjective

@[expose] public section

universe u

namespace DartLean

/-! # `T_101245`: regular ∧ left self-injective ∧ strongly π-regular ⟹ right self-injective

**Statement.**  A von Neumann regular, left self-injective, strongly π-regular ring is right
self-injective.  It is also left and right FPF, which strengthens the planned conclusion.

**Source.**  Hirano–Park (Comm. Algebra 21 (1993) 85–91), as quoted in Faith, *Rings and Things*,
Thm 8.4F: a left self-injective strongly π-regular ring `R` has `J(R)` nil and `R ⧸ J(R)` a finite
product of full matrix rings over self-injective strongly regular rings.  For a regular `R` this
is `R` itself.  Such a product is right self-injective, since a strongly regular ring is
self-injective on both sides once it is on one side (Utumi), and right FPF.

**Proof formalized here** (`SPRRegularSI.exists_full_abelianIdem`, no type theory and no maximal
quotient rings).  `R` has a full abelian idempotent `G`.
1. Every nonzero idempotent lies over a nonzero abelian idempotent.  Otherwise iterated halving
   yields orthogonal corners with nilpotents of unbounded index.  By left self-injectivity they
   glue into one element `x`, and `xⁿ = xⁿ⁺¹ y` kills them all.
2. A maximal family of abelian idempotents with orthogonal central covers glues into one
   abelian `m` with central cover `1`.
3. Generalized comparability (via a maximal matching between `R e` and `R f`) and Dedekind
   finiteness show that central idempotents of `R m R` are dense.  Each comes with a count of
   copies of `R m v` inside `R v`.  Nilpotents again bound the counts on a maximal orthogonal
   family, and gluing gives `1 ∈ R m R`.

Then `G R G` is strongly regular and left self-injective, hence right self-injective and FPF,
and Morita invariance transfers this to `R` (`P_80_right_and_P_79_right_of_full_abelianIdem`).
-/

variable {R : Type u} [Ring R]

/-- **T_101245** (matching `T_101245/LOG.yaml`, side codes `0:14 ∧ 2:80 ∧ 0:45 ⟹ 3:80 ∧ 1:79`):
*von Neumann regular ∧ left self-injective ∧ strongly π-regular ⟹ right self-injective ∧ FPF on
both sides.* -/
@[dart_ring_theorem]
theorem T_101245 : P_14 R ∧ P_80.left R ∧ P_45 R → P_80.right R ∧ P_79.left R ∧ P_79.right R :=
  fun ⟨h14, h80, h45⟩ => SPRRegularSI.P_80_right_and_P_79 h14 h80 h45

/-- The mirror of `T_101245`. -/
theorem T_101245_mirror :
    P_14 R ∧ P_80.right R ∧ P_45 R → P_80.left R ∧ P_79.right R ∧ P_79.left R :=
  fun ⟨h14, h80, h45⟩ =>
    let h := T_101245 (R := Rᵐᵒᵖ) ⟨P_14.symmetric h14, h80, P_45.symmetric h45⟩
    ⟨(RingProperty.left_iff_right_op R).mpr h.1, h.2.1, (RingProperty.left_iff_right_op R).mpr h.2.2⟩

end DartLean
