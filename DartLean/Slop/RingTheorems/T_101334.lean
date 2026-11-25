module

public import DartLean.Slop.FPF.FPFPiRegularCorner

@[expose] public section

universe u

namespace DartLean

/-! # `T_101334` — π-regular ∧ PI ∧ right FPF ⟹ right self-injective

**Statement.** A π-regular PI ring that is right FPF is right self-injective (side codes
`0:46 ∧ 0:51 ∧ 3:79 ⟹ 3:80`, `symmetric: false`, so the engine also applies the left mirror
`T_101334_left`).

**Source.** No published source is known.  The proof uses R. L. Snider, Comm. Algebra, doi
10.1081/AGB-100107937 (proof of Thm 1),
and Goodearl, *Von Neumann Regular Rings*, Lemma 7.17, as models for step 2.

**Proof** (left-handed; `J = J(R)`, `S = R ⧸ J`).

1. *Nil radical, bounded index* (`FPFPiRegularNil`).  π-regularity makes `J` nil and passes to
   `S`, which is semiprimitive.  The PI identity bounds the index of nilpotence of `S`.
2. *Central matrix summands* (`FPFPiRegular.exists_matrixCornerSummand_le`).  In a semiprimitive
   π-regular ring of bounded index `n`, every nonzero two-sided ideal contains a central
   idempotent `f` with `f S ≅ Mₘ(A)`, `m ≤ n`, `A` strongly regular.  Zorn gives a dense
   orthogonal family `fᵢ` of them.
3. *`S = ∏ fᵢ S`* (`FPFPiRegularPatch.exists_family_surjective`).  Left FPF applied to a graph
   module gives a denominator identity in `S`.  Modulo a maximal ideal of the product, the image
   of `S` is a π-regular subring of a matrix ring over a division ring satisfying that identity,
   hence everything (`PIRegularStalk`); a support-idempotent argument then shows `S` is onto.
4. *Full idempotent with strongly regular corner* (`FPFPiRegularCorner.exists_full_corner`).
   Patch the `(0,0)` matrix units of the `fᵢ S` into an idempotent `ē` of `S`.  It is full
   (`Σ sₐ ē tₐ = 1`) and `ē S ē` is reduced and regular.  Lift `ē` to an idempotent `e` of `R`
   modulo the nil `J`; `e` is full.
5. *The corner* `C = eRe` is left FPF (`MP_8_P_79`), π-regular (`MP_7_P_46`, so `J(C)` is nil),
   and `C ⧸ J(C) ≅ ē S ē` is strongly regular.  Hence `J(C)` is the left singular ideal and `C`
   is left self-injective (`FPFPiRegSing.injective_of_fpf_of_nil`).
6. *Morita invariance* (`MP_1_P_80`) gives left self-injectivity of `R`.

**Hypotheses.**  The PI hypothesis `P_51` is used only in step 1, to bound the index of
nilpotence of `S`.  The proof shows more: left FPF + nil `J` + `R ⧸ J` π-regular of bounded
index ⟹ left self-injective.  DaRT has no property for "bounded index", so `P_51` stays.
-/

variable {R : Type u} [Ring R]

/-- **T_101334, left mirror**: π-regular ∧ PI ∧ left FPF ⟹ left self-injective. -/
theorem T_101334_left : P_46 R ∧ P_51 R ∧ P_79.{u}.left R → P_80.left R := by
  rintro ⟨h46, h51, h79⟩
  exact FPFPiRegularCorner.injective_of_fpf h79 h46 h51

/-- **T_101334** (side codes `0:46 ∧ 0:51 ∧ 3:79 ⟹ 3:80`): π-regular ∧ PI ∧ right FPF ⟹ right
self-injective. -/
@[dart_ring_theorem]
theorem T_101334 : P_46 R ∧ P_51 R ∧ P_79.{u}.right R → P_80.right R := by
  rintro ⟨h46, h51, h79⟩
  exact T_101334_left (R := Rᵐᵒᵖ) ⟨P_46.symmetric h46, P_51.symmetric h51, h79⟩

end DartLean
