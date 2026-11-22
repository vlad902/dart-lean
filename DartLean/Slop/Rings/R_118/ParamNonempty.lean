module

public import DartLean.Slop.Rings.R_118.Witness
public import DartLean.Slop.FreeField.UniversalField
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Star.Free
public import DartLean.Slop.FreeField.Op

@[expose] public section

namespace DartLean.R_118.Param

universe u

/-! # The vacuity guard for `R_118.Param`

`R_118.Param` is **inhabited**: Cohn's witness `K = 𝔉(k⟨x_{ij}⟩)` exists.  This
combines `Param.nonempty_of_hasUniversalFieldOfFractions` (`Witness.lean`) with the construction of the free field
(`DartLean/Slop/FreeField/UniversalField.lean`).
So the theorems about `R_118.Gen prm` are **not vacuous**.
-/

/-- `R_118.Param` is inhabited, in every universe. -/
theorem nonempty : Nonempty Param.{u} :=
  haveI : CharZero (ULift.{u} ℚ) :=
    ⟨fun m n h => by exact_mod_cast congrArg ULift.down h⟩
  nonempty_of_hasUniversalFieldOfFractions (ULift.{u} ℚ)
    (FreeField.hasUniversalFieldOfFractions_freeAlgebra _ _)

/-- **Cohn's witness at `k = ℚ`**: `K = 𝔉(ℚ⟨x_{ij}⟩)` (`FreeField.fullLoc`), `α(x_{ij}) = x_{i+1,j}`,
`δ(x_{ij}) = x_{i,j+1}`.  DaRT's `RING_000118` uses the same construction over `Dᵒᵖ` instead
(`cohnOp`, below). -/
noncomputable def cohn : Param.{0} :=
  letI := FreeField.fullLocDivisionRing (R := FreeAlgebra ℚ (ℕ × ℕ))
  Witness.param (FreeField.isUniversalFieldOfFractions_fullLoc
    (R := FreeAlgebra ℚ (ℕ × ℕ)))

/-- The embedding `ℚ⟨x_{ij}⟩ → Dᵒᵖ`, `r ↦ op (ι (reverse r))`, where `D = 𝔉(ℚ⟨x_{ij}⟩)` and
`reverse` is the word-reversal anti-automorphism (`star`), which fixes every `x_{ij}`. -/
noncomputable def cohnOpEmbedding :
    letI := FreeField.fullLocDivisionRing (R := FreeAlgebra ℚ (ℕ × ℕ))
    FreeAlgebra ℚ (ℕ × ℕ) →+* (FreeField.FullLoc (FreeAlgebra ℚ (ℕ × ℕ)))ᵐᵒᵖ :=
  (RingHom.op (FreeField.toFullLoc (FreeAlgebra ℚ (ℕ × ℕ)))).comp
    (starRingEquiv : FreeAlgebra ℚ (ℕ × ℕ) ≃+* (FreeAlgebra ℚ (ℕ × ℕ))ᵐᵒᵖ).toRingHom

/-- `cohnOpEmbedding` sends each generator `x_{ij}` to `op x_{ij}`. -/
theorem cohnOpEmbedding_x (p : ℕ × ℕ) :
    cohnOpEmbedding (Witness.x ℚ p) =
      MulOpposite.op (FreeField.toFullLoc (FreeAlgebra ℚ (ℕ × ℕ)) (Witness.x ℚ p)) := by
  simp [cohnOpEmbedding, Witness.x, FreeAlgebra.star_ι]

/-- `Dᵒᵖ` is a universal field of fractions of `ℚ⟨x_{ij}⟩`, via `cohnOpEmbedding`. -/
theorem isUniversalFieldOfFractions_cohnOp :
    letI := FreeField.fullLocDivisionRing (R := FreeAlgebra ℚ (ℕ × ℕ))
    FreeField.IsUniversalFieldOfFractions _ cohnOpEmbedding :=
  letI := FreeField.fullLocDivisionRing (R := FreeAlgebra ℚ (ℕ × ℕ))
  ((FreeField.isUniversalFieldOfFractions_fullLoc (R := FreeAlgebra ℚ (ℕ × ℕ))).op).comp_ringEquiv
    starRingEquiv

/-- **DaRT's witness for `RING_000118`**: `K = Dᵒᵖ` with `D = 𝔉(ℚ⟨x_{ij}⟩)`, embedded by
`cohnOpEmbedding` (`x_{ij} ↦ op x_{ij}`, `cohnOpEmbedding_x`), and `α`, `δ` the extensions of
`α(x_{ij}) = x_{i+1,j}`, `δ(x_{ij}) = x_{i,j+1}` (`Witness.alphaK_ι_x`, `Witness.deltaK_ι_x` at
`isUniversalFieldOfFractions_cohnOp`).  `R_118.Gen cohnOp` is DaRT's `D[t; α, δ]ᵒᵖ`
(`Def.lean`). -/
noncomputable def cohnOp : Param.{0} :=
  letI := FreeField.fullLocDivisionRing (R := FreeAlgebra ℚ (ℕ × ℕ))
  Witness.param isUniversalFieldOfFractions_cohnOp

end DartLean.R_118.Param
