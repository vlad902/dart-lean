module

public import DartLean.Slop.Rings.R_205.FreeFieldExt
public import DartLean.Slop.FreeField.UniversalField
public import DartLean.Slop.OreExtension.OrePolyDivision
public import Mathlib.LinearAlgebra.Dimension.Localization

@[expose] public section

/-! # `RING_000205`: Cohn's field `L = E(t; α, δ)`

Cohn, *Skew Fields* (1995) §5.9 / *Skew Field Constructions* (1977) §5.6, with `|Λ| = 1`, `n = 2`,
`ω = −1`:

* `E = 𝔘(F⟨x_{ij}⟩)` is the free field, here `FreeField.FullLoc (FreeAlgebra F (ℕ × ℕ))` with the
  division ring structure `fullLocDivisionRing` (installed as an instance on the `def` `E F` only,
  never globally on `FullLoc`);
* `α`, `δ` are Cohn's endomorphism and `α`-derivation of `E` (`FreeFieldExt.lean`), in Cohn's
  right-operator convention `(ab)^δ = a^δ b^α + a b^δ`, with `δα = −αδ`;
* `L = E(t; α, δ)` is the field of fractions of Cohn's skew polynomial ring `E[t; α, δ]`, whose
  elements are `Σ tⁱ cᵢ` and whose commutation rule is **`c t = t c^α + c^δ`** (Cohn's, `ofE_mul_t`).

**Convention.** The repo's Ore extension `DartLean.OrePoly δ` has coefficients on the left and the
rule `t a = σ(a) t + δ(a)` for a `σ`-derivation with `δ(ab) = σ(a)δ(b) + δ(a)b`.  Cohn's ring is
its mirror image, and we build it *literally* by passing to opposite rings: `δop` is Cohn's `δ`
viewed on `Eᵐᵒᵖ`, where Cohn's Leibniz rule becomes the repo's; `P F = OrePoly (δop F)` is
`E[t; α, δ]ᵐᵒᵖ`; it is a left principal ideal domain (`OrePoly.isPrincipalIdealRing`), hence left
Noetherian, hence satisfies Mathlib's (left) Ore condition; `Lop F = P[P⁰⁻¹]` is its division ring
of left fractions `s⁻¹r`; and `L F = (Lop F)ᵐᵒᵖ`, the division ring of right fractions `r s⁻¹` of
Cohn's `E[t; α, δ]` (Cohn's `E[t; α, δ]` is a right PID and right Ore).
-/

namespace DartLean.R_205

open DartLean.FreeField OreLocalization MulOpposite
open scoped nonZeroDivisors

universe u

variable (F : Type u) [Field F]

/-- Cohn's `E = 𝔘(F⟨x_{ij}⟩)`, the free field on `x_{ij}`, `i, j ∈ ℕ`. -/
def E : Type u := FullLoc (C F)

noncomputable instance : DivisionRing (E F) := fullLocDivisionRing (R := C F)

instance : Nontrivial (E F) := inferInstance

/-- The embedding `ι : C → E`. -/
noncomputable def ιE : C F →+* E F := toFullLoc (C F)

theorem isUniversal_E : IsUniversalFieldOfFractions (E F) (ιE F) :=
  isUniversalFieldOfFractions_fullLoc (R := C F)

/-- Cohn's `α` on `E`: `x_{ij} ↦ (−1)ⁱ x_{i,j+1}`. -/
noncomputable def αE : E F →+* E F := αK (isUniversal_E F)

/-- Cohn's `δ` on `E`: `x_{ij} ↦ x_{i+1,j}`, `(ab)^δ = a^δ b^α + a b^δ`. -/
noncomputable def δE (a : E F) : E F := δK (isUniversal_E F) a

theorem αE_ι (r : C F) : αE F (ιE F r) = ιE F (σ F r) := αK_ι _ r

theorem δE_ι (r : C F) : δE F (ιE F r) = ιE F (δC F r) := δK_ι _ r

theorem δE_add (a b : E F) : δE F (a + b) = δE F a + δE F b := δK_add _ a b

theorem δE_mul (a b : E F) : δE F (a * b) = δE F a * αE F b + a * δE F b := δK_mul _ a b

/-- **`δα = −αδ`** (Cohn: `δα = ωαδ`, `ω = −1`, right operators composed left to right, i.e.
`c^{δα} = (c^δ)^α`); in function notation `α (δ a) = −δ (α a)`. -/
theorem αE_δE (a : E F) : αE F (δE F a) = -δE F (αE F a) := αK_δK _ a

/-- Cohn's `δ` as a repo-convention `αᵒᵖ`-derivation of `Eᵐᵒᵖ`. -/
noncomputable def δop : OreDerivation (E F)ᵐᵒᵖ (RingHom.op (αE F)) where
  toFun a := op (δE F a.unop)
  map_add' a b := by simp [δE_add]
  leibniz' a b := by
    apply unop_injective
    simp [δE_mul]

theorem δop_op (a : E F) : δop F (op a) = op (δE F a) := rfl

/-- `P F = E[t; α, δ]ᵐᵒᵖ` (repo convention over `Eᵐᵒᵖ`). -/
abbrev P : Type u := OrePoly (δop F)

instance : IsDomain (P F) := OrePoly.isDomain_of_injective _ (RingHom.injective _)

instance : IsPrincipalIdealRing (P F) := OrePoly.isPrincipalIdealRing _

/-- `P` is (left) Ore: a nontrivial left Noetherian ring has the strong rank condition, hence a
domain with it is Ore (Mathlib, Cohn *Skew Fields* Prop. 1.3.6). -/
noncomputable instance : OreSet (P F)⁰ :=
  Classical.choice nonempty_oreSet_of_strongRankCondition

/-- The division ring of fractions of `P`. -/
abbrev Lop : Type u := OreLocalization (P F)⁰ (P F)

/-- **Cohn's `L = E(t; α, δ)`**, the division ring of fractions of `E[t; α, δ]`. -/
abbrev L : Type u := (Lop F)ᵐᵒᵖ

/-- The embedding `P → Lop` is injective. -/
theorem numerator_injective :
    Function.Injective (numeratorRingHom : P F →+* Lop F) :=
  numeratorHom_inj inf_le_left

/-- The variable `t ∈ L`. -/
noncomputable def t : L F := op (numeratorRingHom (OrePoly.X (δop F)))

/-- The embedding `E → L`. -/
noncomputable def ofE : E F →+* L F :=
  (RingHom.op ((numeratorRingHom : P F →+* Lop F).comp (OrePoly.C (δop F)))).comp
    (RingEquiv.opOp (E F)).toRingHom

theorem unop_ofE (c : E F) :
    unop (ofE F c) = numeratorRingHom (OrePoly.C (δop F) (op c)) := rfl

theorem ofE_injective : Function.Injective (ofE F) := fun a b h => by
  have h' := numerator_injective F (congrArg unop h)
  exact op_injective (OrePoly.C_injective _ h')

/-- **Cohn's commutation rule** `c t = t c^α + c^δ` in `L`. -/
theorem ofE_mul_t (c : E F) : ofE F c * t F = t F * ofE F (αE F c) + ofE F (δE F c) := by
  apply unop_injective
  simp only [unop_mul, unop_add, unop_ofE, t, unop_op, ← map_mul, ← map_add, OrePoly.X_mul_C,
    δop_op, RingHom.op_apply_apply]

/-- `t` does not commute with `x₀₀`: `x₀₀ t − t x₀₀^α = x₁₀ ≠ 0`, in fact
`x₀₀ t − t x₀₀ ≠ 0` because its constant term (in `t`) is `x₀₀^δ = x₁₀`. -/
theorem ofE_mul_t_ne : ofE F (ιE F (x F (0, 0))) * t F ≠ t F * ofE F (ιE F (x F (0, 0))) := by
  intro h
  have h' := congrArg unop h
  simp only [unop_mul, unop_ofE, t, unop_op, ← map_mul] at h'
  have h1 := numerator_injective F h'
  have h0 := congrArg (fun p => OrePoly.coeff (δop F) p 0) h1
  simp only [OrePoly.coeff_X_mul_zero] at h0
  rw [← pow_one (OrePoly.X (δop F)), ← OrePoly.monomial_eq, OrePoly.coeff_monomial] at h0
  simp only [OrePoly.C_apply, OrePoly.coeff_monomial, ite_true, one_ne_zero, ite_false] at h0
  rw [δop_op, δE_ι, δC_x] at h0
  have := op_injective h0
  exact FreeAlgebra.ι_ne_zero _ ((isUniversal_E F).injective (this.trans (map_zero _).symm))

end DartLean.R_205
