module

public import DartLean.Slop.FreeAlgebra.CohnEmbedding.Closure
public import Mathlib.Algebra.Field.Opposite

@[expose] public noncomputable section

/-! # Cohn's embedding theorem (Cohn 1961, Thm 4.3; *Skew Fields* Th. 2.6.2 + 2.6.5)

A ring `R` with a separated `ℤ`-valued valuation `v` whose associated graded ring satisfies the
right Ore condition on leading forms (`LeadingRightOre`) embeds in a skew field `CohnField`,
which carries a valuation `cohnVal` extending `v` (`cohnVal_cohnEmbed`), is complete for it
(`isCompleteVal_cohnVal`), and in which the right fractions `r s⁻¹` of `R` are dense
(`exists_rightFraction_near'`).

The construction is Lichtman's `t`-trick (*Skew Fields* pp. 85–88), carried out left-handedly in
`CohnEmbedding/` and applied here to `Rᵐᵒᵖ` (Mathlib's `OreLocalization` is the left one, the
hypothesis is right Ore):

* `LaurentVal`: `B = R[t, t⁻¹]`, `ṽ(Σ tⁱ xᵢ) = min (v xᵢ + i)` is a valuation;
* `OreModT`: the Ore condition modulo `tⁿ` for `U = {ṽ = 0}` in `C = {ṽ ≥ 0}`; this needs the
  Ore condition on *all* of `gr R`, derived here from the leading-form one by a Euclid argument;
* `Levels`: `Sₙ = (C/tⁿC)_U`; `Field`: `S = lim Sₙ` is a local domain, `D = S[t⁻¹]` a skew field
  containing `R`;
* `Valuation`, `Complete`: the valuation `w` on `D`, `w|_R = v`, `D` complete;
* `Closure`: the closure `K̄ ⊆ D` of the fractions of `R` is a complete division subring in which
  the fractions are dense. **`CohnField = K̄`** (mirrored), not `D`: the fractions of `R` need not
  be dense in `D` itself (see `Closure.lean`, a gap in *Skew Fields* Th. 2.6.5).

Main results: `instDivisionRingCohnField`, `cohnEmbed`, `cohnEmbed_injective`, `cohnVal`,
`cohnVal_cohnEmbed`, `isCompleteVal_cohnVal`, `exists_rightFraction_near'`.
-/

namespace DartLean.CohnEmbedding

universe u

open MulOpposite

variable {R : Type u} [Ring R]

/-- `v` on `Rᵐᵒᵖ`. -/
def opVal (v : AddValuation R (WithTop ℤ)) : AddValuation Rᵐᵒᵖ (WithTop ℤ) :=
  AddValuation.of (fun x => v x.unop) (by simp) (by simp) (fun x y => v.map_add _ _)
    (fun x y => by simp [v.map_mul, add_comm])

theorem opVal_apply (v : AddValuation R (WithTop ℤ)) (x : Rᵐᵒᵖ) : opVal v x = v x.unop := rfl

variable {v : AddValuation R (WithTop ℤ)}

theorem separated_opVal (h : Separated v) : Separated (opVal v) := fun x hx =>
  unop_injective (by simpa using h _ hx)

theorem leadingLeftOre_opVal (h : LeadingRightOre v) : LeadingLeftOre (opVal v) := by
  intro x y hx hy
  obtain ⟨x', y', hx', hy', hlt⟩ := h x.unop y.unop (by simpa using hx) (by simpa using hy)
  refine ⟨op x', op y', by simpa using hx', by simpa using hy', ?_⟩
  simp only [opVal_apply, unop_mul, unop_sub, unop_op]
  exact hlt

instance [h : Fact (Separated v)] : Fact (Separated (opVal v)) := ⟨separated_opVal h.out⟩

instance [h : Fact (LeadingRightOre v)] : Fact (LeadingLeftOre (opVal v)) :=
  ⟨leadingLeftOre_opVal h.out⟩

/-! ### The construction, with the hypotheses as `Fact` instances -/

section FactVersion

variable (v) [Fact (Separated v)] [Fact (LeadingRightOre v)]

/-- `K̄ᵐᵒᵖ` for `Rᵐᵒᵖ`. -/
abbrev CohnFieldF : Type u := (↥(closureField (opVal v)))ᵐᵒᵖ

/-- `Rᵐᵒᵖ → K̄`. -/
def embK : Rᵐᵒᵖ →+* closureField (opVal v) :=
  (embedL (opVal v)).codRestrict (closureField (opVal v)) (embedL_mem_closureField _)

/-- The embedding `R → K̄ᵐᵒᵖ`. -/
def cohnEmbedF : R →+* CohnFieldF v where
  toFun x := op (embK v (op x))
  map_one' := by
    rw [op_one, RingHom.map_one, op_one]
  map_mul' x y := by
    rw [op_mul, RingHom.map_mul, op_mul]
  map_zero' := by
    rw [op_zero, RingHom.map_zero, op_zero]
  map_add' x y := by
    rw [op_add, RingHom.map_add, op_add]

theorem cohnEmbedF_apply (x : R) :
    cohnEmbedF v x = op ⟨embedL (opVal v) (op x), embedL_mem_closureField _ _⟩ := rfl

theorem cohnEmbedF_injective : Function.Injective (cohnEmbedF v) := fun x y h => by
  rw [cohnEmbedF_apply, cohnEmbedF_apply] at h
  have := congrArg Subtype.val (op_injective h)
  exact op_injective (embedL_injective (opVal v) this)

/-- The valuation on `K̄ᵐᵒᵖ`. -/
def cohnValF : AddValuation (CohnFieldF v) (WithTop ℤ) :=
  AddValuation.of (fun x => valD (opVal v) (x.unop : CohnFieldL (opVal v)))
    (by simp) (by simp)
    (fun x y => by
      change _ ≤ valD (opVal v) (((unop (x + y)) : closureField (opVal v)) : CohnFieldL (opVal v))
      rw [unop_add]
      exact (valD (opVal v)).map_add _ _)
    (fun x y => by simp [add_comm])

theorem cohnValF_apply (x : CohnFieldF v) :
    cohnValF v x = valD (opVal v) (x.unop : CohnFieldL (opVal v)) := rfl

theorem cohnValF_cohnEmbedF (x : R) : cohnValF v (cohnEmbedF v x) = v x := by
  rw [cohnValF_apply, cohnEmbedF_apply, unop_op]
  exact valD_embedL (opVal v) (op x)

theorem isCompleteVal_cohnValF : IsCompleteVal (cohnValF v) := by
  intro f hf
  obtain ⟨L, hL⟩ := isCompleteVal_closure (opVal v) (fun n => (f n).unop) hf
  exact ⟨op L, hL⟩

theorem exists_rightFraction_near (d : CohnFieldF v) (M : ℤ) :
    ∃ r s : R, s ≠ 0 ∧
      (M : WithTop ℤ) ≤ cohnValF v (d - cohnEmbedF v r * (cohnEmbedF v s)⁻¹) := by
  obtain ⟨f, ⟨r', s', hs', rfl⟩, h⟩ := (d.unop).property M
  refine ⟨r'.unop, s'.unop, fun h0 => hs' (unop_injective (by simpa using h0)), ?_⟩
  rw [cohnValF_apply, cohnEmbedF_apply, cohnEmbedF_apply, op_unop, op_unop, ← op_inv, ← op_mul,
    unop_sub, unop_op]
  exact h

end FactVersion

/-! ### The statements in interface form -/

variable (v)

/-- **Cohn's complete valued skew field** of a ring with a separated valuation whose graded ring
is right Ore (Cohn 1961, Thm 4.3): the closure of the fractions of `R` in Lichtman's field. -/
abbrev CohnField (hsep : Separated v) (hOre : LeadingRightOre v) : Type u :=
  @CohnFieldF R _ v (Fact.mk hsep) (Fact.mk hOre)

variable (hsep : Separated v) (hOre : LeadingRightOre v)

instance instDivisionRingCohnField : DivisionRing (CohnField v hsep hOre) :=
  letI : Fact (Separated v) := ⟨hsep⟩
  letI : Fact (LeadingRightOre v) := ⟨hOre⟩
  MulOpposite.instDivisionRing (α := closureField (opVal v))

/-- The embedding `R → CohnField`. -/
def cohnEmbed : R →+* CohnField v hsep hOre :=
  letI : Fact (Separated v) := ⟨hsep⟩
  letI : Fact (LeadingRightOre v) := ⟨hOre⟩
  cohnEmbedF v

theorem cohnEmbed_injective : Function.Injective (cohnEmbed v hsep hOre) :=
  letI : Fact (Separated v) := ⟨hsep⟩
  letI : Fact (LeadingRightOre v) := ⟨hOre⟩
  cohnEmbedF_injective v

/-- The valuation on `CohnField`. -/
def cohnVal : AddValuation (CohnField v hsep hOre) (WithTop ℤ) :=
  letI : Fact (Separated v) := ⟨hsep⟩
  letI : Fact (LeadingRightOre v) := ⟨hOre⟩
  cohnValF v

/-- The valuation of `CohnField` extends `v`. -/
theorem cohnVal_cohnEmbed (x : R) : cohnVal v hsep hOre (cohnEmbed v hsep hOre x) = v x :=
  letI : Fact (Separated v) := ⟨hsep⟩
  letI : Fact (LeadingRightOre v) := ⟨hOre⟩
  cohnValF_cohnEmbedF v x

/-- `CohnField` is complete for its valuation. -/
theorem isCompleteVal_cohnVal : IsCompleteVal (cohnVal v hsep hOre) :=
  letI : Fact (Separated v) := ⟨hsep⟩
  letI : Fact (LeadingRightOre v) := ⟨hOre⟩
  isCompleteVal_cohnValF v

/-- The right fractions `r s⁻¹` of `R` are dense in `CohnField`. -/
theorem exists_rightFraction_near' (d : CohnField v hsep hOre) (M : ℤ) :
    ∃ r s : R, s ≠ 0 ∧ (M : WithTop ℤ) ≤
      cohnVal v hsep hOre (d - cohnEmbed v hsep hOre r * (cohnEmbed v hsep hOre s)⁻¹) :=
  letI : Fact (Separated v) := ⟨hsep⟩
  letI : Fact (LeadingRightOre v) := ⟨hOre⟩
  exists_rightFraction_near v d M

end DartLean.CohnEmbedding
