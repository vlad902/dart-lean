module

public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_165.Properties
public import DartLean.Slop.Rings.R_100157.Def
public import DartLean.Slop.NCAdicCompletion.Triangular
public import DartLean.Slop.Rings.R_100081.Def
public import DartLean.Slop.Rings.R_100229.KerrPowerSeriesOreWitness
public import DartLean.Slop.Rings.R_101678.Def
public import DartLean.Slop.RingRelations.MatrixPatterns

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_94`

DaRT `has_metaproperty: false` rows whose witness relation involves a family ring
(parametrized `R_<m> prm`), instantiated at a concrete / nonempty parameter. -/

namespace DartLean

/-- **Arbitrary corners — REFUTED** (`METAPROP_000007`, DaRT-unrecorded).  In
`T = [[ℚ⟨x,y⟩, N], [0, ℚ]]` with `N = ∏_a ℚ⟨x,y⟩ / ℚ⟨x,y⟩ a`, every regular element is a unit, so
`T` is Ore (`R_100157.P_94_left`), while its corner `E₁₁ T E₁₁ ≅ ℚ⟨x,y⟩ = R_165` is not
(`not_P_94_left_R_165`).  (Same mechanism as Chatters, Proc. Edinburgh Math. Soc. 23 (1980),
Ex. 2.2: off-diagonal annihilators make regularity in `T` stronger than in the corner.) -/
@[dart_metaproperty]
theorem not_MP_7_P_94.{u} : ¬ MP_7.{u} P_94 :=
  (Triangular.cornerOf_A (A := FreeAlgebra ℚ (Fin 2)) (B := ℚ)
    (N := R_100157.Mod (FreeAlgebra ℚ (Fin 2)))).not_MP_7
    (P_94.ulift_iff.mpr (R_100157.P_94_left (A := FreeAlgebra ℚ (Fin 2))))
    (fun h => not_P_94_left_R_165 (P_94.ulift_iff.mp h))

/-- The left Ore condition fails to pass to a full corner. The matrix ring of the
triangular Weyl-idealizer witness is left Ore, while the full matrix-unit corner
is the non-Ore triangular ring itself. -/
@[dart_metaproperty]
theorem not_MP_8_P_94.{u} : ¬ MP_8.{u} P_94 :=
  (MatrixPatterns.fullCornerOf (B := R_101678.RingType) (n := 2) (by decide)).not_MP_8
    (P_94.ulift_iff.mpr R_101678.matrix_ore)
    (fun h => R_101678.not_ore (P_94.ulift_iff.mp h))

/-- **`I`-adic completions — REFUTED** (`METAPROP_000013`, DaRT-unrecorded).  The Ore triangular
ring `T = [[ℚ⟨x,y⟩, N], [0, ℚ]]` of `not_MP_7_P_94` has the idempotent ideal
`[[0, N], [0, ℚ]] = T E₂₂ T`, so its completion at that ideal is `T ⧸ T E₂₂ T ≅ ℚ⟨x,y⟩ = R_165`,
which is not Ore (`Triangular.not_MP_13_of_A`). -/
@[dart_metaproperty]
theorem not_MP_13_P_94.{u} : ¬ MP_13.{u} P_94 :=
  Triangular.not_MP_13_of_A (A := FreeAlgebra ℚ (Fin 2)) (B := ℚ)
    (N := R_100157.Mod (FreeAlgebra ℚ (Fin 2)))
    (P_94.ulift_iff.mpr (R_100157.P_94_left (A := FreeAlgebra ℚ (Fin 2))))
    (fun h => not_P_94_left_R_165 (P_94.ulift_iff.mp h))


/-- **Polynomial rings — REFUTED** (`METAPROP_000012`, DaRT-unrecorded).  Cedó–Herbera, *The Ore
condition for polynomial and power series rings*, Comm. Algebra 23 (1995), Lemma 2.9: `∏ₙ Mₙ(ℚ)`
is Ore (`R_100081.P_94_left`), but its polynomial ring is not
(`R_100081.not_P_94_left_polynomial`): `1 − aX` (`a` the unboundedly nilpotent shift) has no
Ore partner against `E₀₀`. -/
@[dart_metaproperty]
theorem not_MP_12_P_94.{u} : ¬ MP_12.{u} P_94 :=
  (show PolynomialRingOf (Polynomial (R_100081.S ℚ)) (R_100081.S ℚ) from ⟨RingEquiv.refl _⟩).not_MP_12
    (P_94.ulift_iff.mpr R_100081.P_94_left)
    (fun h => R_100081.not_P_94_left_polynomial (P_94.ulift_iff.mp h))

/-- **Power series rings — REFUTED** (`METAPROP_000014`, DaRT-unrecorded).  J. W. Kerr, *The power
series ring over an Ore domain need not be Ore*, J. Algebra 75 (1982) 175–177, mirrored to the left:
`R_100229.Rinf` (inside the free field on `x_{ij}`) is an Ore domain but `Rinf⟦t⟧` is not Ore
(`R_100229.exists_witness`). The witness is a domain; the same ring refutes `MP_14 P_69`. -/
@[dart_metaproperty]
theorem not_MP_14_P_94.{u} : ¬ MP_14.{u} P_94 := by
  obtain ⟨R, _, h1, h2⟩ := R_100229.exists_witness
  exact (show PowerSeriesOf (PowerSeries R) R from ⟨RingEquiv.refl _⟩).not_MP_14
    (P_94.ulift_iff.mpr h1.2)
    (fun h => h2 (P_94.ulift_iff.mp h))

end DartLean
