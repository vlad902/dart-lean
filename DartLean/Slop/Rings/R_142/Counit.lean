module

public import DartLean.Slop.Rings.R_142.Def

@[expose] public section

namespace DartLean

/-! # The counit `R_142 = R_93 ⊗_ℚ R_93 ↠ R_93`

`R_93 = ℚ·1 + S` comes with an augmentation `R_93.toQ : R_93 ↠ ℚ` (quotient by the socle), so
`R_142 = R_93 ⊗_ℚ R_93` comes with

  `counit : a ⊗ b ↦ a · (toQ b) · 1`,

a `ℚ`-algebra map (the two factors' images commute because the second lands in the central copy of
`ℚ`).  It splits `includeLeft`, which therefore is **injective** — the fact needed to know that
elements of `R_93` stay nonzero in the tensor product — and it is **surjective**, which transports
the failure of `PROP_000051` from `R_93` to `R_142`.

This routes entirely around the projective-dimension-`1` left ideal of
`Rings/R_142/ProjectiveDimension.lean` and needs no flatness or faithful-flatness input beyond what
`Rings/R_142/Def.lean` already has. -/

/-- The counit `R_93 ⊗_ℚ R_93 → R_93`, `a ⊗ b ↦ a · toQ(b)`. -/
noncomputable def R_142.counit : R_142 →ₐ[ℚ] R_93 :=
  Algebra.TensorProduct.lift (AlgHom.id ℚ R_93) ((Algebra.ofId ℚ R_93).comp R_93.toQ)
    (fun x y => (Algebra.commutes (R_93.toQ y) x).symm)

theorem R_142.counit_includeLeft (x : R_93) : R_142.counit (R_142.includeLeft x) = x := by
  have := Algebra.TensorProduct.lift_comp_includeLeft (AlgHom.id ℚ R_93)
    ((Algebra.ofId ℚ R_93).comp R_93.toQ) (fun x y => (Algebra.commutes (R_93.toQ y) x).symm)
  exact congrArg (fun f : R_93 →ₐ[ℚ] R_93 => f x) this

/-- `includeLeft : R_93 → R_142` is split by the counit, hence injective. -/
theorem R_142.includeLeft_injective : Function.Injective R_142.includeLeft :=
  Function.LeftInverse.injective R_142.counit_includeLeft

theorem R_142.counit_surjective : Function.Surjective R_142.counit :=
  fun x => ⟨R_142.includeLeft x, R_142.counit_includeLeft x⟩

end DartLean
