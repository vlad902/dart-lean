module

public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.RingProperties.P_71.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000031`: a von Neumann regular ring is semihereditary (on the left and right).

DART states the conclusion two-sidedly; following this repo's convention we formalize the
left-handed reading (`P_71.left`, i.e. every finitely generated *left* ideal is projective). The
right-handed half falls out for free at any call site by instantiating this theorem at `Rᵐᵒᵖ`,
since `P_14` is a `SymmetricRingProperty` (`P_14 R → P_14 Rᵐᵒᵖ`) and `P_71.right R` is by definition
`P_71.left Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T_31 : P_14 R → P_71.left R ∧ P_71.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P_14, P_71]
  intro hreg I hI
  obtain ⟨e, heI, he⟩ := exists_idempotent_gen_of_vonNeumannRegular hreg I hI
  -- `x ↦ x * e` retracts `R` onto `I`, so `I` is a direct summand of the projective module `R`
  let s : R →ₗ[R] I :=
    { toFun := fun r => ⟨r * e, by simpa [smul_eq_mul] using I.smul_mem r heI⟩
      map_add' := fun a b => by ext; simp [add_mul]
      map_smul' := fun a x => by ext; simp [mul_assoc] }
  exact Module.Projective.of_split I.subtype s (LinearMap.ext fun x => Subtype.ext (he x x.property))

end DartLean
