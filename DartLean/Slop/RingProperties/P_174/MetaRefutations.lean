module

public import DartLean.Slop.RingProperties.P_174.Def
public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.Slop.Framework.BooleanWitnessFieldFamily
public import DartLean.Slop.Rings.R_100250.Def
public import DartLean.Slop.Products.PiBooleanProducts
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Inv
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-! # Hand-written refutations for `P_174` -/

namespace DartLean

open LocNonLocal in
/-- DaRT-unrecorded: `PROP_000174` does not satisfy `METAPROP_000009` (localization).
`R₃ = k⟦x⟧⟦y⟧⟦z⟧` is linearly compact, hence has `P_174` (`T_529`); `T₃ = R₃[1/(x+y)]` has the
nonzero ideal `ker(z ↦ 0)` with quotient `k⟦x⟧⟦y⟧[1/(x+y)]`, a non-local domain, hence not linearly
compact (`not_P_174_nlWitness3`).
Engine: `DartLean/Slop/Localization/LocalizationNonLocalEngine.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_174.{u} : ¬ MP_9.{u} P_174 :=
  fun h => not_P_174_nlWitness3 (h (Submonoid.powers nlS3) (P_174_base NLBase3))

section

universe u

/-- The two coordinates of `PairIndex` are distinct. -/
theorem pairIndex_zero_ne_one : (ULift.up (0 : Fin 2) : PairIndex.{u}) ≠ ULift.up 1 := by
  intro hcon
  exact absurd (congrArg ULift.down hcon) (by decide)

/-- **Finite products — REFUTED.**  `ℤ` is almost maximal, `ℤ × ℤ` is not: modulo the kernel of the
first projection (a nonzero ideal) the quotient is `ℤ`, which is not linearly compact. -/
@[dart_metaproperty]
theorem not_MP_5_P_174 : ¬ MP_5.{u} P_174 := by
  classical
  intro h
  dsimp [MP_5, RingProperty.left] at h
  have hprod : P_174.left (∀ _ : PairIndex.{u}, IntWitness.{u}) :=
    h (fun _ : PairIndex.{u} => IntWitness.{u}) (fun _ => P_174_intWitness)
  obtain ⟨hcomm, hP⟩ := hprod
  set f := Pi.evalRingHom (fun _ : PairIndex.{u} => IntWitness.{u}) (ULift.up 0) with hf
  set g : (∀ _ : PairIndex.{u}, IntWitness.{u}) :=
    fun j => if j = ULift.up 0 then 0 else 1 with hg
  have hIne : RingHom.ker f ≠ ⊥ := by
    intro hbot
    have hmem : g ∈ RingHom.ker f := by
      rw [RingHom.mem_ker, hf, hg]
      simp
    rw [hbot, Ideal.mem_bot] at hmem
    have hval := congrFun hmem (ULift.up 1)
    simp [hg, Ne.symm pairIndex_zero_ne_one] at hval
  exact not_P_171_intWitness
    (P_171.well_defined
      (RingHom.quotientKerEquivOfSurjective (f := f) (PiIdeal.evalRingHom_surjective _))
      (hP (RingHom.ker f) hIne))

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000174`).  Both are **false**, for the single reason that kills every
`commutative_only` DART property at once.

`PROP_000174` ("almost maximal ring") is `commutative_only: true` in DART and is built here via
`SymmetricRingProperty.ofCommRingProperty`, so `P_174.left R` forces `IsMulCommutative R`.  The
witness ring is `IntWitness.{u}` (`ULift ℤ`, almost maximal by `P_174_intWitness`), which is nontrivial; but `Matrix (Fin 2) (Fin 2) R` is **never**
commutative once `R` is nontrivial (`not_isMulCommutative_matrix_two`: the matrix units satisfy
`E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that ring at `n = 2`, and
`MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita equivalent to
`Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: commutativity is the standard example of a
**non**-Morita-invariant property (Lam, *Lectures on Modules and Rings*, §18), so no property
whose defining condition includes it can be Morita invariant or matrix-stable. -/

/-- **`MP_14` (power series rings) — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_14_P_174 : ¬ MP_14.{u} P_174 := by
  intro h14
  dsimp [MP_14] at h14
  exact not_P_174_powerSeries_intWitness (h14 (R := IntWitness.{u}) P_174_intWitness)

end

/-- **`MP_11` ("is local") is FALSE for `P_174`.** DaRT-unrecorded. Boolean-witness engine
(`not_MP_11_of_boolean_witness`): every stalk of `BooleanWitness₂` is a field, and every field has
`P_174` (`P_174_of_isField`), but `𝔽₂ × ∏_ℕ 𝔽₂` is not almost maximal: its quotient by the nonzero
ideal `𝔽₂ × 0` is `∏_ℕ 𝔽₂`, which is not a maximal ring. -/
@[dart_metaproperty]
theorem not_MP_11_P_174.{u} : ¬ MP_11.{u} P_174 :=
  not_MP_11_of_boolean_witness BooleanWitness₂.boolean (fun hK => P_174_of_isField hK)
    not_P_174_booleanWitness₂

open R_100250 in
/-- **`MP_13` (`I`-adic completion) — REFUTED.**  DaRT-unrecorded.  `k = 𝔽₂` (lifted),
`O = k[[t^ℚ≥0]]`, `W = O ⧸ tO` (linearly compact, local, nil maximal ideal).  Choose
`h_w ∈ k⟦x⟧` (`w ∈ W`) with `x, h_w` algebraically independent over `k` (possible since
`|W| ≤ |k⟦x⟧| = trdeg`), put `f_w = (w - ε w) + h_w` and `R = Frac k[x, f_w] ∩ W⟦x⟧`.  Every
nonzero element of `R` divides a power of `x` and `R ⧸ xᴺR ≅ W[x] ⧸ (xᴺ)`, so `R` is almost
maximal; but its `(x)`-adic completion maps onto `W⟦x⟧`, hence onto `(O ⧸ t^{1/2}O)⟦x⟧` with
nonzero kernel, which is not linearly compact.  See `DartLean/Slop/Rings/R_100250/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_13_P_174.{u} : ¬ MP_13.{u} P_174 := by
  intro hmp
  obtain ⟨prm⟩ := R_100250.Param.nonempty.{u}
  have : P_174.left (R_100251 ⟨prm⟩) := P_174.well_defined
    (NCAdicCompletion.equivAdicCompletion _)
    (hmp (R := R_100250 prm) _ (span_xR_ne_top (ringR prm.h) (X_mem prm.h))
      (P_174_left_ringR prm.h prm.independent))
  exact not_P_174_left_completion prm.h this

end DartLean
