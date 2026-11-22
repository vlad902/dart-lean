module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_17.Def
public import DartLean.Slop.Rings.R_18.Def
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

namespace DartLean

namespace RR_64

/-- The real algebraic numbers, as a `Subfield ℝ`: the relative algebraic closure of `ℚ` in `ℝ`. -/
noncomputable def AlgR : Subfield ℝ := (algebraicClosure ℚ ℝ).toSubfield

theorem mem_AlgR {x : ℝ} : x ∈ AlgR ↔ IsAlgebraic ℚ x := by
  rw [AlgR, IntermediateField.mem_toSubfield, mem_algebraicClosure_iff]

/-- `AlgR` is closed under square roots of nonnegative elements: if `x` is algebraic and `x ≥ 0`
then `√x` is algebraic, being a root (with `n = 2 > 0`) of the algebraic element `(√x)² = x`
(`IsAlgebraic.of_pow`). -/
theorem AlgR_mem_constructibleSubfields : AlgR ∈ constructibleSubfields := by
  intro x hx hx0
  rw [mem_AlgR] at hx ⊢
  exact IsAlgebraic.of_pow (n := 2) (by norm_num) (by rw [Real.sq_sqrt hx0]; exact hx)

/-- `R_17_subfield ⊆ AlgR`, by minimality of `R_17_subfield := sInf constructibleSubfields`. -/
theorem R_17_subfield_le_AlgR : R_17_subfield ≤ AlgR := sInf_le AlgR_mem_constructibleSubfields

/-- Every element of `R_17_subfield` (viewed as a plain subtype of `ℝ`, not through the
`R_17` wrapper — so that `Algebra ℚ ↥R_17_subfield` is found by ordinary instance search, as the
canonical `ℚ`-algebra structure on a characteristic-zero field) is algebraic over `ℚ`. -/
instance : Algebra.IsAlgebraic ℚ (↥R_17_subfield) :=
  ⟨fun x => (isAlgebraic_algebraMap_iff
    (show Function.Injective (algebraMap (↥R_17_subfield) ℝ) from Subtype.val_injective)).mp
    (mem_AlgR.mp (R_17_subfield_le_AlgR x.property))⟩

/-- The universal lift `↥R_17_subfield →ₐ[ℚ] AlgebraicClosure ℚ`, at the concrete underlying
type of `R_17` (see the instance above). -/
noncomputable def emb : (↥R_17_subfield) →+* AlgebraicClosure ℚ :=
  (IsAlgClosed.lift (R := ℚ) (S := ↥R_17_subfield) (M := AlgebraicClosure ℚ)).toRingHom

theorem emb_injective : Function.Injective emb := RingHom.injective _

end RR_64

/-- `RINGRELATION_000064`: `RING_000017` (constructible numbers) `SUBRING_OF` `RING_000018`
(algebraic numbers). Every constructible number is algebraic (`RR_64.R_17_subfield_le_AlgR`), so
the algebraically-closed `R_18` admits the universal lift `IsAlgClosed.lift`. -/
@[dart_ring_rel]
theorem RR_64 : SubringOf R_17 R_18 := ⟨RR_64.emb, RR_64.emb_injective⟩

end DartLean
