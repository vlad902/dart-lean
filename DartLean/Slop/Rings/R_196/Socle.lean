module

public import DartLean.Slop.Rings.R_196.SquareZeroSocle
public import DartLean.Slop.Socle.SocleNotDivisionRing
public import DartLean.Slop.Rings.R_196.Specialize

@[expose] public section

/-! # Socles of `RING_000196` (`SUB_8` left, `SUB_7` right)

`R_196 = A8 ⋉ M` with `A8 = ℚ⟨x_ij, x'_ij⟩` a domain that is not a division ring, so `A8` has zero
socle on both sides (`socle_eq_bot_of_not_isUnit`).  A minimal one-sided ideal of `A8 ⋉ M`
therefore lies in `0 ⋉ M`, and the one-sided ideals inside `0 ⋉ M` are the one-sided
`A8`-submodules of `M` (`R_196.Data.mem_socle_iff`).  Hence

* left socle `= 0 ⋉ Soc(_{A8} D/W)`,
* right socle `= 0 ⋉ Soc((D/W)_{A8})`.

The value thus depends on the parameter `D` only through the socle of the `A8`-bimodule
`M = D/W`. -/

namespace DartLean

universe u

open FreeField R196 _root_.TrivSqZeroExt MulOpposite

namespace R_196

variable (prm : R_196.Param.{u})

/-- `fst : A8 ⋉ M → A8` as a ring hom. -/
def fstRingHom : T prm →+* A8 where
  toFun := fst
  map_one' := fst_one
  map_mul' := fst_mul
  map_zero' := fst_zero
  map_add' := fst_add

/-- `inr : M → A8 ⋉ M` as an additive hom. -/
def inrAddHom : M prm →+ T prm where
  toFun := inr
  map_zero' := inr_zero _
  map_add' := inr_add _

/-- The square-zero data of `A8 ⋉ M` over `A8`. -/
noncomputable def socleData : R_196.Data (T prm) A8 (M prm) where
  π := fstRingHom prm
  ι := inrAddHom prm
  π_surjective a := ⟨inl a, fst_inl (M prm) a⟩
  ι_injective := inr_injective
  mem_range x hx := ⟨x.snd, by
    change inr x.snd = x
    ext
    · exact hx.symm
    · rfl⟩
  π_ι m := fst_inr A8 m
  mul_ι s m := mul_inr_eq s m

/-- The square-zero data of `(A8 ⋉ M)ᵐᵒᵖ` over `A8ᵐᵒᵖ`. -/
noncomputable def socleDataOp : R_196.Data (T prm)ᵐᵒᵖ A8ᵐᵒᵖ (M prm) where
  π := (fstRingHom prm).op
  ι := (opAddEquiv : T prm ≃+ (T prm)ᵐᵒᵖ).toAddMonoidHom.comp (inrAddHom prm)
  π_surjective a := ⟨op (inl a.unop), by simp [fstRingHom]⟩
  ι_injective := op_injective.comp inr_injective
  mem_range x hx := ⟨x.unop.snd, by
    change op (inr x.unop.snd) = x
    apply unop_injective
    ext
    · exact (congrArg unop hx).symm
    · rfl⟩
  π_ι m := by
    change op (fst (inr (R := A8) m)) = 0
    rw [fst_inr, op_zero]
  mul_ι s m := by
    change s * op (inr m) = op (inr (op (fst s.unop) • m))
    rw [← op_unop s, ← op_mul, inr_mul_eq]
    rfl

theorem socle_A8_eq_bot : Ring.socle A8 = ⊥ :=
  socle_eq_bot_of_not_isUnit (gen_ne_zero 0) (not_isUnit_gen 0)

theorem socle_A8_op_eq_bot : Ring.socle A8ᵐᵒᵖ = ⊥ :=
  socle_op_eq_bot_of_not_isUnit (gen_ne_zero 0) (not_isUnit_gen 0)

end R_196

/-- **`SUB_8` (left socle) for `RING_000196`**: `0 ⋉ Soc(_{A8} D/W)` — the elements with zero
`A8`-part whose `D/W`-part lies in the socle of `D/W` as a left `A8`-module. -/
theorem R_196_mem_socle_iff (prm : R_196.Param.{u}) (x : R_196 prm) :
    x ∈ Ring.socle (R_196 prm) ↔
      TrivSqZeroExt.fst (x : R_196.T prm) = 0 ∧
        TrivSqZeroExt.snd (x : R_196.T prm) ∈ TauCeti.socle FreeField.R196.A8 (R_196.M prm) := by
  change x ∈ Ring.socle (R_196.T prm) ↔ _
  rw [(R_196.socleData prm).mem_socle_iff R_196.socle_A8_eq_bot]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨fst_inr A8 m, hm⟩
  · rintro ⟨h0, hm⟩
    refine ⟨_, hm, ?_⟩
    change inr (x : R_196.T prm).snd = x
    ext
    · exact h0.symm
    · rfl

/-- **`SUB_7` (right socle) for `RING_000196`**: `0 ⋉ Soc((D/W)_{A8})` — the elements with zero
`A8`-part whose `D/W`-part lies in the socle of `D/W` as a right `A8`-module. -/
theorem R_196_mem_socle_op_iff (prm : R_196.Param.{u}) (X : (R_196 prm)ᵐᵒᵖ) :
    X ∈ Ring.socle (R_196 prm)ᵐᵒᵖ ↔
      TrivSqZeroExt.fst (X.unop : R_196.T prm) = 0 ∧
        TrivSqZeroExt.snd (X.unop : R_196.T prm) ∈
          TauCeti.socle FreeField.R196.A8ᵐᵒᵖ (R_196.M prm) := by
  change X ∈ Ring.socle (R_196.T prm)ᵐᵒᵖ ↔ _
  rw [(R_196.socleDataOp prm).mem_socle_iff R_196.socle_A8_op_eq_bot]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨fst_inr A8 m, hm⟩
  · rintro ⟨h0, hm⟩
    refine ⟨_, hm, ?_⟩
    change op (inr (X.unop : R_196.T prm).snd) = X
    apply unop_injective
    ext
    · exact h0.symm
    · rfl

end DartLean
