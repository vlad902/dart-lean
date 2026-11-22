module

public import DartLean.Slop.ChainConditions.CompositionLength

@[expose] public section

namespace DartLean

/-!
# The **right-hand** cell of DART's `DIM_000002`

DART records composition length on both sides: `left_dimension` is `ℓ(R R)` and
`right_dimension` is `ℓ(Rᵐᵒᵖ Rᵐᵒᵖ)`.  `DartLean/Slop/ChainConditions/CompositionLength.lean` is stated almost
entirely on the left.  This file is the mechanical mirror: for each left-hand criterion whose
hypothesis is a **symmetric** ring property (`SymmetricRingProperty`), the same hypothesis also
kills the right-hand cell, and for a surjection `R ↠ S` the opposite ring hom `Rᵐᵒᵖ ↠ Sᵐᵒᵖ`
does the same job on the right.

For a **commutative** ring the two cells simply agree — that is `length_op_eq_length`, already in
`CompositionLength.lean`, and it settles most of DART's right-hand column.
-/

variable {R : Type*} [Ring R]

/-! ### Transport along a surjection -/

/-- The opposite of a surjective ring hom is surjective. -/
theorem RingHom.op_surjective {S : Type*} [Ring S] {f : R →+* S}
    (hf : Function.Surjective f) : Function.Surjective (RingHom.op f) := by
  intro y
  obtain ⟨x, hx⟩ := hf y.unop
  exact ⟨MulOpposite.op x, MulOpposite.unop_injective hx⟩

/-- **Right-hand `length_self_eq_top_of_surjective`.** -/
theorem length_op_eq_top_of_surjective {S : Type*} [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) (hS : Module.length Sᵐᵒᵖ Sᵐᵒᵖ = ⊤) :
    Module.length Rᵐᵒᵖ Rᵐᵒᵖ = ⊤ :=
  length_self_eq_top_of_surjective (RingHom.op f) (RingHom.op_surjective hf) hS

/-- `ℓ(ℤᵐᵒᵖ) = ∞`. -/
theorem length_int_op_eq_top : Module.length ℤᵐᵒᵖ ℤᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length ℤ]; exact length_int_eq_top

/-! ### Symmetric-hypothesis criteria

Each is `length_self_eq_top_of_not_P_<n>` applied to `Rᵐᵒᵖ`, the hypothesis being transported by
`SymmetricRingProperty.symmetric_iff`. -/

/-- Not semilocal (`¬ P_24`) ⟹ the **right** composition length is `∞`. -/
theorem length_op_eq_top_of_not_P_24 (h : ¬ P_24 R) : Module.length Rᵐᵒᵖ Rᵐᵒᵖ = ⊤ :=
  length_self_eq_top_of_not_P_24 (R := Rᵐᵒᵖ) fun hop =>
    h ((SymmetricRingProperty.symmetric_iff R P_24).mpr hop)

/-- Jacobson radical not nilpotent (`¬ P_21`) ⟹ the **right** composition length is `∞`. -/
theorem length_op_eq_top_of_not_P_21 (h : ¬ P_21 R) : Module.length Rᵐᵒᵖ Rᵐᵒᵖ = ⊤ :=
  length_self_eq_top_of_not_P_21 (R := Rᵐᵒᵖ) fun hop =>
    h ((SymmetricRingProperty.symmetric_iff R P_21).mpr hop)

/-- Jacobson radical not nil (`¬ P_22`) ⟹ the **right** composition length is `∞`. -/
theorem length_op_eq_top_of_not_P_22 (h : ¬ P_22 R) : Module.length Rᵐᵒᵖ Rᵐᵒᵖ = ⊤ :=
  length_self_eq_top_of_not_P_22 (R := Rᵐᵒᵖ) fun hop =>
    h ((SymmetricRingProperty.symmetric_iff R P_22).mpr hop)

/-- Not stable range 1 (`¬ P_27`) ⟹ the **right** composition length is `∞`. -/
theorem length_op_eq_top_of_not_P_27 (h : ¬ P_27 R) : Module.length Rᵐᵒᵖ Rᵐᵒᵖ = ⊤ :=
  length_self_eq_top_of_not_P_27 (R := Rᵐᵒᵖ) fun hop =>
    h ((SymmetricRingProperty.symmetric_iff R P_27).mpr hop)

/-- Not orthogonally finite (`¬ P_39`) ⟹ the **right** composition length is `∞`. -/
theorem length_op_eq_top_of_not_P_39 (h : ¬ P_39 R) : Module.length Rᵐᵒᵖ Rᵐᵒᵖ = ⊤ :=
  length_self_eq_top_of_not_P_39 (R := Rᵐᵒᵖ) fun hop =>
    h ((SymmetricRingProperty.symmetric_iff R P_39).mpr hop)

/-- Not Dedekind finite (`¬ P_41`) ⟹ the **right** composition length is `∞`. -/
theorem length_op_eq_top_of_not_P_41 (h : ¬ P_41 R) : Module.length Rᵐᵒᵖ Rᵐᵒᵖ = ⊤ :=
  length_self_eq_top_of_not_P_41 (R := Rᵐᵒᵖ) fun hop =>
    h ((SymmetricRingProperty.symmetric_iff R P_41).mpr hop)

/-- No invariant basis number (`¬ P_44`) ⟹ the **right** composition length is `∞`. -/
theorem length_op_eq_top_of_not_P_44 [Nontrivial R] (h : ¬ P_44 R) :
    Module.length Rᵐᵒᵖ Rᵐᵒᵖ = ⊤ :=
  length_self_eq_top_of_not_P_44 (R := Rᵐᵒᵖ) fun hop =>
    h ((SymmetricRingProperty.symmetric_iff R P_44).mpr hop)

end DartLean
