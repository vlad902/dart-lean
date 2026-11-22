module

public import DartLean.Slop.Rings.R_205.Field

@[expose] public section

/-! # `RING_000205`: Cohn 1961's generators inside `L = E(t; α, δ)`

The ring homomorphism `toL : F⟨a, b₀, b₁, …⟩ → L`, `a ↦ t`, `bⱼ ↦ x_{0j}`, and its injectivity:
the free algebra `A` of Cohn 1961 §6 sits inside Cohn 1995's `L`, and `L` is generated as a
division ring by `t` and the `x_{ij}` (not needed and not proved here).  In `L`, Cohn 1961's `D`
(`xD = xa − a·xS`, operators on the right) is `x_{ij}D = x_{ij} t − t x_{ij}^α = x_{i+1,j}`
(`x_mul_t`), i.e. `x_{ij} = [bⱼaⁱ] = bⱼDⁱ`.

Proof of injectivity.  `OreDecomp.equivOre` identifies `A` with the repo-convention Ore extension
`C[t; σ, δ_L]` (`t c = σ(c) t + δ_L(c)`).  Word reversal `rv` on `C = F⟨x_{ij}⟩` intertwines
`σ` with itself and `δ_L` with Cohn's `δ` (`δC (rv r) = rv (δ_L r)`), so
`C[t; σ, δ_L] → P = Eᵐᵒᵖ[t; αᵒᵖ, δᵒᵖ]`, `c ↦ op (ι (rv c))`, `t ↦ t` is a ring hom (`G₀`), injective
coefficientwise; composing with `P ↪ Lop` gives an injective `Φ' : A → Lop = Lᵐᵒᵖ`, and
`toL := op ∘ Φ' ∘ (word reversal on A)`.
-/

namespace DartLean.R_205

open DartLean.FreeField OreLocalization MulOpposite

universe u

variable (F : Type u) [Field F]

/-! ### Word reversal on `C` -/

/-- Word reversal `C → Cᵐᵒᵖ`. -/
noncomputable def revC : C F →+* (C F)ᵐᵒᵖ :=
  (FreeAlgebra.lift F fun p => op (x F p)).toRingHom

/-- Word reversal as an anti-endomorphism of `C`. -/
noncomputable def rv (r : C F) : C F := unop (revC F r)

theorem rv_mul (r s : C F) : rv F (r * s) = rv F s * rv F r := by
  simp [rv]

theorem rv_add (r s : C F) : rv F (r + s) = rv F r + rv F s := by
  simp [rv]

theorem rv_zero : rv F 0 = 0 := by simp [rv]

theorem rv_x (p : ℕ × ℕ) : rv F (x F p) = x F p := by
  simp [rv, revC]

theorem rv_algebraMap (c : F) : rv F (algebraMap F (C F) c) = algebraMap F (C F) c := by
  simp only [rv, revC, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rfl

theorem rv_neg_one_pow (n : ℕ) : rv F ((-1 : C F) ^ n) = (-1) ^ n := by
  have : (-1 : C F) ^ n = algebraMap F (C F) ((-1) ^ n) := by simp
  rw [this, rv_algebraMap]

theorem rv_rv (r : C F) : rv F (rv F r) = r := by
  induction r using FreeAlgebra.induction with
  | grade0 c => rw [rv_algebraMap, rv_algebraMap]
  | grade1 p => rw [rv_x, rv_x]
  | mul r s hr hs => rw [rv_mul, rv_mul, hr, hs]
  | add r s hr hs => rw [rv_add, rv_add, hr, hs]

theorem rv_injective : Function.Injective (rv F) :=
  Function.LeftInverse.injective (rv_rv F)

theorem rv_σ (r : C F) : rv F (σ F r) = σ F (rv F r) := by
  induction r using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes, rv_algebraMap, AlgHom.commutes]
  | grade1 p =>
    rw [σ_x, rv_mul, rv_x, rv_neg_one_pow, rv_x, σ_x]
    exact ((Commute.neg_one_left _).pow_left _).eq.symm
  | mul r s hr hs => rw [map_mul, rv_mul, hr, hs, rv_mul, map_mul]
  | add r s hr hs => rw [map_add, rv_add, hr, hs, rv_add, map_add]

/-- Reversal turns the repo-convention `δ_L` (`OreDecomp.δ`) into Cohn's `δ` (`δC`). -/
theorem δC_rv (r : C F) : δC F (rv F r) = rv F (δ F r) := by
  induction r using FreeAlgebra.induction with
  | grade0 c => rw [rv_algebraMap, δC_algebraMap, δ_algebraMap, rv_zero]
  | grade1 p => rw [rv_x, δC_x, δ_x, rv_x]
  | mul r s hr hs =>
    rw [rv_mul, δC_mul, hr, hs, OreDerivation.leibniz, rv_add, rv_mul, rv_mul, ← rv_σ]
    rfl
  | add r s hr hs => rw [rv_add, δC_add, hr, hs, OreDerivation.map_add, rv_add]

/-! ### `C[t; σ, δ_L] → P` -/

/-- The coefficient map `C → P`, `c ↦ op (ι (rv c))` (a ring hom: two reversals). -/
noncomputable def coefP : C F →+* P F :=
  (OrePoly.C (δop F)).comp ((RingHom.op (ιE F)).comp (revC F))

theorem coefP_apply (c : C F) : coefP F c = OrePoly.C (δop F) (op (ιE F (rv F c))) := rfl

theorem X_mul_coefP (c : C F) :
    OrePoly.X (δop F) * coefP F c =
      coefP F ((σ F : C F →+* C F) c) * OrePoly.X (δop F) + coefP F (δ F c) := by
  rw [coefP_apply, OrePoly.X_mul_C, coefP_apply, coefP_apply, δop_op, δE_ι, δC_rv]
  congr 3
  change op (αE F (ιE F (rv F c))) = _
  rw [αE_ι]
  exact congrArg (fun r => op (ιE F r)) (rv_σ F c).symm

/-- `G₀ : C[t; σ, δ_L] → Eᵐᵒᵖ[t; αᵒᵖ, δᵒᵖ]`, `c ↦ op (ι (rv c))`, `t ↦ t`. -/
noncomputable def G₀ : R F →+* P F :=
  OrePoly.lift (δ F) (coefP F) (OrePoly.X (δop F)) (X_mul_coefP F)

theorem coeff_G₀ (p : R F) (n : ℕ) :
    OrePoly.coeff (δop F) (G₀ F p) n = op (ιE F (rv F (OrePoly.coeff (δ F) p n))) := by
  induction p using OrePoly.induction_linear with
  | zero =>
    rw [map_zero, OrePoly.coeff_zero, OrePoly.coeff_zero, rv_zero, map_zero, op_zero]
  | add p q hp hq => rw [map_add, OrePoly.coeff_add, OrePoly.coeff_add, hp, hq, rv_add,
      map_add, op_add]
  | mono m a =>
    rw [G₀, OrePoly.lift_monomial, coefP_apply, ← OrePoly.monomial_eq, OrePoly.coeff_monomial,
      OrePoly.coeff_monomial]
    split_ifs
    · rfl
    · rw [rv_zero, map_zero, op_zero]

theorem G₀_injective : Function.Injective (G₀ F) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  refine OrePoly.eq_zero_of_forall_coeff_eq_zero _ fun n => ?_
  have h := coeff_G₀ F p n
  rw [hp, OrePoly.coeff_zero] at h
  have h1 : ιE F (rv F (OrePoly.coeff (δ F) p n)) = 0 := op_injective h.symm
  have h2 := (isUniversal_E F).injective (h1.trans (map_zero _).symm)
  exact rv_injective F (h2.trans (rv_zero F).symm)

/-- `Φ' : A → Lop = Lᵐᵒᵖ`, injective. -/
noncomputable def Φ' : A F →+* Lop F :=
  (numeratorRingHom : P F →+* Lop F).comp ((G₀ F).comp (equivOre F).toRingHom)

theorem Φ'_injective : Function.Injective (Φ' F) :=
  (numerator_injective F).comp ((G₀_injective F).comp (equivOre F).injective)

/-! ### Word reversal on `A` and the map `A → L` -/

/-- Word reversal `A → Aᵐᵒᵖ`. -/
noncomputable def revA : A F →+* (A F)ᵐᵒᵖ :=
  (FreeAlgebra.lift F fun o => op (FreeAlgebra.ι F o : A F)).toRingHom

theorem unop_revA_unop_revA (r : A F) : unop (revA F (unop (revA F r))) = r := by
  induction r using FreeAlgebra.induction with
  | grade0 c =>
    simp [revA, MulOpposite.algebraMap_apply]
  | grade1 o => simp [revA]
  | mul r s hr hs => simp only [map_mul, unop_mul, hr, hs]
  | add r s hr hs => simp only [map_add, unop_add, hr, hs]

theorem revA_injective : Function.Injective (revA F) := fun r s h => by
  rw [← unop_revA_unop_revA F r, ← unop_revA_unop_revA F s, h]

/-- **Cohn 1961's generators in `L`**: the ring hom `F⟨a, b₀, b₁, …⟩ → L`, `a ↦ t`,
`bⱼ ↦ x_{0j}`. -/
noncomputable def toL : A F →+* L F := (RingHom.op (Φ' F)).comp (revA F)

theorem toL_a : toL F (a F) = t F := by
  apply unop_injective
  change Φ' F (unop (revA F (a F))) = _
  have : unop (revA F (a F)) = a F := by simp [revA]
  rw [this, Φ', RingHom.comp_apply, RingHom.comp_apply]
  change numeratorRingHom (G₀ F (equivOre F (a F))) = _
  rw [equivOre_a, G₀, OrePoly.lift_X]
  rfl

theorem toL_b (j : ℕ) : toL F (b F j) = ofE F (ιE F (x F (0, j))) := by
  apply unop_injective
  change Φ' F (unop (revA F (b F j))) = _
  have : unop (revA F (b F j)) = b F j := by simp [revA]
  rw [this, Φ', RingHom.comp_apply, RingHom.comp_apply]
  change numeratorRingHom (G₀ F (equivOre F (b F j))) = _
  rw [equivOre_b, G₀, OrePoly.lift_C, coefP_apply, rv_x]
  rfl

/-- `F⟨a, b₀, b₁, …⟩` embeds in `L`. -/
theorem toL_injective : Function.Injective (toL F) := fun _ _ h =>
  revA_injective F (unop_injective (Φ'_injective F (op_injective h)))

/-- Cohn 1961's `D` in `L`: `x_{ij} t − t x_{ij}^α = x_{i+1,j}`, i.e. `x_{ij}D = x_{i+1,j}`. -/
theorem x_mul_t (p : ℕ × ℕ) :
    ofE F (ιE F (x F p)) * t F =
      t F * ofE F (ιE F ((-1 : C F) ^ p.1 * x F (p.1, p.2 + 1))) +
        ofE F (ιE F (x F (p.1 + 1, p.2))) := by
  rw [ofE_mul_t, αE_ι, σ_x, δE_ι, δC_x]

end DartLean.R_205
