module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingRelations.RegularRepresentation
public import DartLean.Slop.Rings.R_12.Def
public import DartLean.Slop.Rings.R_140.Def

@[expose] public section

namespace DartLean

/-- The `ℚ`-vector-space structure on `R_140 = Cyclic3 K140 σ140 11 = Fin 3 → K140`. -/
noncomputable instance RR_88.moduleRat : Module ℚ R_140 :=
  inferInstanceAs (Module ℚ (Fin 3 → K140))

instance RR_88.isScalarTower : IsScalarTower ℚ F140 R_140 :=
  inferInstanceAs (IsScalarTower ℚ F140 (Fin 3 → K140))

/-- `dim_ℚ R_140 = [F₁₄₀ : ℚ] · dim_{F₁₄₀} R_140 = 4 · 9 = 36`. -/
theorem RR_88.finrank_rat : Module.finrank ℚ R_140 = 36 := by
  rw [← Module.finrank_mul_finrank ℚ F140 R_140, finrank_F140, finrank_R_140]

/-- `RINGRELATION_000088`: `RING_000140` (division ring with an antihomomorphism but no
involution) `SUBRING_OF` `RING_000012` (`Mₙ(ℚ)`).
DaRT's `RING_000012` is the family `Mₙ(ℚ)`, `n > 1`; `R_140` is `36`-dimensional over `ℚ`
(`RR_88.finrank_rat`), so the relation holds exactly when `36 ∣ n`: a unital embedding
`R_140 → Mₙ(ℚ)` makes `ℚⁿ` an `R_140`-vector space, so `36 ∣ n`, and conversely block-diagonal
copies of the regular representation embed it. It is stated for the concrete member `n = 36`.  The embedding is the left regular representation (`RegularRepresentation`). -/
@[dart_ring_rel]
theorem RR_88 : SubringOf R_140 (R_12 ⟨36, by norm_num⟩) :=
  RegularRepresentation.exists_injective_matrix_rat (A := R_140) (n := 36) (by norm_num)
    RR_88.finrank_rat

end DartLean
