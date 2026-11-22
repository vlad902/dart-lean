module

public import DartLean.Slop.Idealization.SkewSquareZeroJacobson
public import DartLean.Slop.Dimension.FiniteRingComputations
public import DartLean.Slop.Idealization.SkewSquareZeroLength
public import DartLean.Slop.Idealization.SkewSquareZeroLoewy

@[expose] public section

universe u

namespace DartLean

namespace SkewSquareZero

/-! # The radical of `k[x; σ]/(x²)` and of its opposite squares to zero and is nonzero

These are the two inputs of `socle_eq_jacobson_of_isLocalRing` and
`mem_singularIdeal_iff_of_isLocalRing` (`FiniteRingComputations.lean`), which then give the
socles and singular ideals of `RING_000038`, `RING_000040` and `RING_000110`: all four are `J`. -/

variable {k : Type*} [Field k] [MulSemiringAction (Multiplicative ℕ) k]

/-- `J(Dual k)` squares to zero. -/
theorem dual_jacobson_mul_eq_zero :
    ∀ a ∈ Ring.jacobson (Dual k), ∀ b ∈ Ring.jacobson (Dual k), a * b = 0 := by
  have h0 : Ring.jacobson k = ⊥ := le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le
  intro a ha b hb
  rw [TrivSqZeroExt.mem_jacobson_iff, h0, Ideal.mem_bot] at ha hb
  exact mul_eq_zero_of_fst ha hb

/-- For `A ≅ (Dual k)ᵐᵒᵖ`, `J(A)` squares to zero. -/
theorem jacobson_mul_eq_zero_of_equivOpDual {A : Type*} [Ring A] (e : A ≃+* (Dual k)ᵐᵒᵖ) :
    ∀ a ∈ Ring.jacobson A, ∀ b ∈ Ring.jacobson A, a * b = 0 := by
  intro a ha b hb
  rw [mem_jacobson_iff_fst_eq_zero e] at ha hb
  apply e.injective
  rw [map_mul, map_zero]
  exact op_mul_eq_zero_of_fst ha hb

/-- For `A ≅ (Dual k)ᵐᵒᵖ`, `J(A) ≠ 0`. -/
theorem jacobson_ne_bot_of_equivOpDual {A : Type*} [Ring A] (e : A ≃+* (Dual k)ᵐᵒᵖ) :
    Ring.jacobson A ≠ ⊥ := by
  intro h
  have hmem : e.symm (MulOpposite.op (pair 0 1)) ∈ Ring.jacobson A := by
    rw [mem_jacobson_iff_fst_eq_zero e, RingEquiv.apply_symm_apply]; rfl
  rw [h, Ideal.mem_bot, RingEquiv.map_eq_zero_iff, MulOpposite.op_eq_zero_iff,
    pair_eq_zero_iff] at hmem
  exact one_ne_zero hmem.2

section Equiv

variable {A : Type*} [Ring A] [IsLocalRing A] (e : A ≃+* (Dual k)ᵐᵒᵖ)
include e

/-- **Left socle of `A ≅ k[x; σ]/(x²)`**: the elements with zero constant coefficient (`= J`). -/
theorem mem_socle_iff_of_equivOpDual (x : A) :
    x ∈ Ring.socle A ↔ TrivSqZeroExt.fst (e x).unop = 0 := by
  rw [mem_socle_iff_of_isLocalRing (jacobson_mul_eq_zero_of_equivOpDual e)
    (jacobson_ne_bot_of_equivOpDual e), mem_jacobson_iff_fst_eq_zero e]

/-- **Right socle of `A ≅ k[x; σ]/(x²)`**: `J` again. -/
theorem op_mem_socle_iff_of_equivOpDual (x : A) :
    MulOpposite.op x ∈ Ring.socle Aᵐᵒᵖ ↔ TrivSqZeroExt.fst (e x).unop = 0 := by
  rw [op_mem_socle_iff_of_isLocalRing (jacobson_mul_eq_zero_of_equivOpDual e)
    (jacobson_ne_bot_of_equivOpDual e), mem_jacobson_iff_fst_eq_zero e]

/-- **Left singular ideal of `A ≅ k[x; σ]/(x²)`**: `J`. -/
theorem mem_singularIdeal_iff_of_equivOpDual (x : A) :
    x ∈ singularIdeal A ↔ TrivSqZeroExt.fst (e x).unop = 0 := by
  rw [mem_singularIdeal_iff_of_isLocalRing (jacobson_mul_eq_zero_of_equivOpDual e)
    (jacobson_ne_bot_of_equivOpDual e), mem_jacobson_iff_fst_eq_zero e]

/-- **Right singular ideal of `A ≅ k[x; σ]/(x²)`**: `J`. -/
theorem op_mem_singularIdeal_iff_of_equivOpDual (x : A) :
    MulOpposite.op x ∈ singularIdeal Aᵐᵒᵖ ↔ TrivSqZeroExt.fst (e x).unop = 0 := by
  rw [op_mem_singularIdeal_iff_of_isLocalRing (jacobson_mul_eq_zero_of_equivOpDual e)
    (jacobson_ne_bot_of_equivOpDual e), mem_jacobson_iff_fst_eq_zero e]

end Equiv

/-! ### Global dimension of `Dual k`

`J = 0 ⊕ k` is a loop: `R ⧸ J ≅ k` is a summand of `J`.  The splitting `J → k` is `σ⁻¹ ∘ π`,
where `π : k → σ(k)` is a `σ(k)`-linear retraction with `π 1 = 1`; it is semilinear exactly as the
twisted left action on `J` requires.  No finiteness of `[k : σ(k)]` is needed. -/

/-- A `σ(k)`-linear retraction twisted back to `k`: additive `ψ` with `ψ (σ a * d) = a * ψ d` and
`ψ 1 = 1`. -/
theorem exists_twisted_retraction (k : Type*) [Field k] [MulSemiringAction (Multiplicative ℕ) k] :
    ∃ ψ : k →+ k, (∀ a d, ψ (SkewPolynomial.φ a * d) = a * ψ d) ∧ ψ 1 = 1 := by
  let φ : k →+* k := SkewPolynomial.φ
  let L := φ.fieldRange
  let eL : k ≃+* L := φ.rangeRestrictFieldEquiv
  let f : L →ₗ[L] k := Algebra.linearMap L k
  have hf : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective L k)
  obtain ⟨π, hπ⟩ := f.exists_leftInverse_of_injective hf
  refine ⟨(eL.symm.toAddMonoidHom).comp π.toAddMonoidHom, fun a d => ?_, ?_⟩
  · have h1 : φ a * d = (eL a : L) • d := rfl
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe]
    change eL.symm (π (φ a * d)) = a * eL.symm (π d)
    rw [h1, map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply]
  · change eL.symm (π 1) = 1
    have : π (f 1) = 1 := by rw [← LinearMap.comp_apply, hπ, LinearMap.id_apply]
    have h1 : f 1 = 1 := map_one (algebraMap L k)
    rw [h1] at this
    rw [this, map_one]

/-- **`Dual k` has infinite left global dimension**, for any field `k` and any twist. -/
theorem globalDimension_dual_eq_top {k : Type u} [Field k]
    [MulSemiringAction (Multiplicative ℕ) k] : globalDimension.{u} (Dual k) = ⊤ := by
  obtain ⟨ψ, hψ, hψ1⟩ := exists_twisted_retraction k
  let χ : Dual k →+* k :=
    { toFun := TrivSqZeroExt.fst
      map_one' := rfl
      map_mul' := fun x y => TrivSqZeroExt.fst_mul x y
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hχ : ∀ x, χ x = TrivSqZeroExt.fst x := fun _ => rfl
  let β : RingHom.ker χ →+ k :=
    { toFun := fun x => ψ (TrivSqZeroExt.snd x.val).val
      map_zero' := by simp only [ZeroMemClass.coe_zero, TrivSqZeroExt.snd_zero]; exact ψ.map_zero
      map_add' := fun x y => by
        simp only [Submodule.coe_add, TrivSqZeroExt.snd_add]
        exact ψ.map_add _ _ }
  refine globalDimension_eq_top_of_loop_char χ (fun a => ⟨pair a 0, rfl⟩)
    (v := pair 0 1) rfl ?_ ?_ ?_ β ?_ ?_
  · rw [Ne, pair_eq_zero_iff]; exact fun h => one_ne_zero h.2
  · intro a ha; exact mul_eq_zero_of_fst ha rfl
  · intro a ha; exact mul_eq_zero_of_fst rfl ha
  · rintro r ⟨x, hx⟩
    have hx0 : TrivSqZeroExt.fst x = 0 := hx
    change ψ (TrivSqZeroExt.snd (r * x)).val = TrivSqZeroExt.fst r * ψ (TrivSqZeroExt.snd x).val
    rw [TrivSqZeroExt.snd_mul, hx0, MulOpposite.op_zero, zero_smul, add_zero]
    rw [Twist.smul_def, Twist.val_mk, hψ]
  · change ψ (TrivSqZeroExt.snd (pair (0 : k) 1)).val = 1
    rw [snd_val_pair, hψ1]

/-! ### Uniform dimension of `Dual k`

When `[k : σ(k)] = n < ∞`, `Dual k` is left Artinian, its socle is `J = 0 ⊕ k`, and `J` has length
`n` (its left submodules are the `σ(k)`-subspaces of `k`).  So `udim = n`. -/

/-- The left socle of `Dual k` is `subIdeal ⊤ = 0 ⊕ k`. -/
theorem socle_dual_eq_subIdeal_top {k : Type u} [Field k]
    [MulSemiringAction (Multiplicative ℕ) k] :
    Ring.socle (Dual k) = subIdeal (⊤ : Submodule k (Twist k)) := by
  have h0 : Ring.jacobson k = ⊥ := le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le
  ext z
  rw [mem_socle_iff_of_isLocalRing dual_jacobson_mul_eq_zero dual_jacobson_ne_bot,
    TrivSqZeroExt.mem_jacobson_iff, h0, Ideal.mem_bot, mem_subIdeal]
  simp

/-- **`udim (Dual k) = [k : σ(k)]`** when the index is finite. -/
theorem udim_dual_eq {k : Type u} [Field k] [MulSemiringAction (Multiplicative ℕ) k]
    [FiniteDimensional ↥(SkewPolynomial.φ (R := k)).fieldRange k] :
    udim (Dual k) (Dual k) = Module.finrank ↥(SkewPolynomial.φ (R := k)).fieldRange k := by
  have : IsArtinianRing (Dual k) := isArtinianRing_dual_iff.mpr inferInstance
  refine udim_self_eq_of_length_socle ?_
  rw [socle_dual_eq_subIdeal_top, ← length_twist_eq_length_subIdealTop, length_twist_eq_finrank]

end SkewSquareZero

end DartLean
