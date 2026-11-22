module

public import DartLean.Slop.Rings.R_135.P_131
public import DartLean.Slop.Rings.R_100080.Def
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita
public import DartLean.Slop.Products.PiPowerSeries
public import DartLean.Slop.RingTheorems.T_353
public import DartLean.Slop.Framework.ZeroRingWitness

@[expose] public section

/-! # Hand-written refutations for `P_131` -/

namespace DartLean

/-- **`MP_12` (polynomial rings) is FALSE for `P_131`.**  DART-unrecorded.  DaRT's own
`RING_000135` (Stacks [02JE](https://stacks.math.columbia.edu/tag/02JE)) is catenary
(`P_131_R_135`, Krull dimension `2`), but its polynomial ring is not
(`not_P_131_polynomial_R_135`). -/
@[dart_metaproperty]
theorem not_MP_12_P_131.{u} : ¬ MP_12.{u} P_131 := fun h => by
  obtain ⟨prm⟩ := R_135.Param.nonempty.{u}
  exact not_P_131_polynomial_R_135 prm (h (P_131_R_135 prm))

/-- **`MP_15` (finite-type commutative algebras) is FALSE for `P_131`.**  DART-unrecorded.
`MP_15 ⟹ MP_12` for a commutative-only property (`MP_12_of_MP_15_of_isMulCommutative`), and
`not_MP_12_P_131`.  (Equivalently: catenary `⟹` universally catenary fails on `RING_000135`.) -/
@[dart_metaproperty]
theorem not_MP_15_P_131.{u} : ¬ MP_15.{u} P_131 := fun h =>
  not_MP_12_P_131 (MP_12_of_MP_15_of_isMulCommutative P_131 (fun h => h.1) h)

/-- **`MP_13` (adic completion) is FALSE for `P_131`**.  `(∏_ℕ 𝔽₂)[X]` is catenary
(even universally), its `(X)`-adic completion `(∏_ℕ 𝔽₂)⟦X⟧` is not: ultrafilter primes
`Q(n^L) ⊊ ⋯ ⊊ Q(n⁰)` give arbitrarily long chains between two fixed primes.  See
`DartLean/Slop/Dimension/BooleanPolyCompletionNotCatenary.lean`. -/
@[dart_metaproperty]
theorem not_MP_13_P_131 : ¬ MP_13.{u} P_131 := fun h =>
  BoolPolyCompletion.not_P_131_completion (h _ BoolPolyCompletion.span_X_ne_top
    (T_353 (MP_12_P_132 BoolPolyCompletion.P_132_B)))

/-- **`MP_14` (power series) is FALSE for `P_131`**: `∏_ℕ 𝔽₂` is catenary (even universally),
`(∏_ℕ 𝔽₂)⟦X⟧` is not. -/
@[dart_metaproperty]
theorem not_MP_14_P_131 : ¬ MP_14.{u} P_131 := fun h =>
  BoolPolyCompletion.not_P_131_powerSeries (h (T_353 BoolPolyCompletion.P_132_B))

open BoolPolyCompletion in
/-- **`MP_6` (arbitrary products) is FALSE for `P_131`**.  Each factor `𝔽₂⟦X⟧` is
universally catenary (Noetherian Cohen–Macaulay), but `∏_ℕ 𝔽₂⟦X⟧ ≅ (∏_ℕ 𝔽₂)⟦X⟧` is not catenary.
See `DartLean/Slop/Rings/R_100080/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_6_P_131 : ¬ MP_6.{u} P_131 :=
  not_MP_6_of_powerSeries P_131 (fun _ : ULift.{u} ℕ => F.{u})
    (fun _ => T_353 R_100080.P_132_powerSeries_F) R_100080.not_P_131_powerSeries_ulift

end DartLean
