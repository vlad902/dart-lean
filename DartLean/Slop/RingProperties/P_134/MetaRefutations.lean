module

public import DartLean.Slop.RingProperties.P_134.Meta
public import DartLean.Slop.RingProperties.P_134.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingProperties.P_134.DualNumberSeqJ2Stalks
public import DartLean.Slop.Rings.R_100054.Def
public import DartLean.Slop.Excellence.IntExcellent
public import DartLean.Slop.Rings.R_100247.PowerSeriesNotJ2
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita
public import DartLean.Slop.Framework.ZeroRingWitness
@[expose] public section

/-! # Hand-written refutations for `P_134` -/

namespace DartLean

section

universe u

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000134`).  Both are **false**, for the single reason that kills every `commutative_only`
DART property at once.

`PROP_000134` ("J-2") is `commutative_only: true` in DART and is built here via `SymmetricRingProperty.ofCommRingProperty`,
so `P_134.left R` forces `IsMulCommutative R`.  The witness is `QWitness.{u}` (`ULift ℚ`, a field hence J-2), which is nontrivial; but
`Matrix (Fin 2) (Fin 2) QWitness.{u}` is **never** commutative (`not_isMulCommutative_matrix_two`: the
matrix units satisfy `E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that
ring at `n = 2`, and `MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita
equivalent to `Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: a Morita-invariant or matrix-stable property is
by definition insensitive to passing to `Mₙ(R)`, and no property whose defining condition includes
commutativity can be (Lam, *Lectures on Modules and Rings*, §18: commutativity is the standard
example of a **non**-Morita-invariant property). -/

end

/-- **`MP_11` ("is local") is FALSE for `P_134` (J-2).**  DART-unrecorded.  Witness
`A = 𝔽₂·1 ⊕ ⨁_ℕ 𝔽₂[ε]` (`DualSeq.R`, `DartLean/Slop/Rings/R_100204/Def.lean`): every stalk is a
finite `𝔽₂`-algebra (`𝔽₂[ε]` or `𝔽₂`), hence J-2 (`DualSeq.isJ2_stalk`), while `A` is not J-1
(`DualSeq.not_isOpen_regularLocus`), hence not J-2 (J-2 applied to `A` over itself). -/
@[dart_metaproperty]
theorem not_MP_11_P_134.{v} : ¬ MP_11.{v} P_134 := fun h =>
  DualSeq.not_isOpen_regularLocus.{v}
    (isClosed_compl_iff.mp ((h (R := DualSeq.R.{v}) fun p _ =>
      ⟨inferInstance, DualSeq.isJ2_stalk p⟩).2 _ inferInstance))

/-- **`MP_6` (arbitrary products) is FALSE for `P_134` (J-2).**  DART-unrecorded.  `ℤ` is J-2
(`isJ2_int`, Stacks 07QS), but `∏_ℕ ℤ` is not even J-1 (`R_100054.not_P_141_PiZW`,
`DartLean/Slop/Rings/R_100054/Def.lean`), hence not J-2. -/
@[dart_metaproperty]
theorem not_MP_6_P_134.{v} : ¬ MP_6.{v} P_134 := by
  intro h
  obtain ⟨hc, hj⟩ := h (fun _ : R_100054.Ix.{v} => R_100054.ZW.{v})
    fun _ => P_134.ulift_iff.mpr ⟨inferInstance, isJ2_int⟩
  refine R_100054.not_P_141_PiZW.{v} ⟨hc, ?_⟩
  exact isClosed_compl_iff.mp (hj _ inferInstance)

/-- **`MP_14` (power series) is FALSE for `P_134` (J-2).**  DART-unrecorded.  Witness: Nagata's
non-excellent DVR `V ⊆ K⟦t⟧`, `K = 𝔽₂(x₀, x₁, …)` (`R_100247.NagataDVR.V`, `DartLean/Slop/Rings/R_100247/R_100247.NagataDVR.lean`;
Matsumura, *Commutative Algebra*, 2nd ed. 1980, (34.B) Example).  `V` is a Noetherian local ring
of dimension one, hence J-2 (`R_100247.NagataDVR.isJ2`, Stacks 07PJ), but `V⟦X⟧` is not
(`R_100247.NagataDVR.not_isJ2_powerSeries`, `DartLean/Slop/Rings/R_100247/PowerSeriesNotJ2.lean`): the finite
`V⟦X⟧`-algebra `V⟦X⟧[G] ⊆ K⟦t⟧⟦X⟧`, `G = Σᵢ xᵢ₊₁ tⁱ ∏_{j<i}(X - t^{j+1})`, has a regular generic
point but infinitely many non-normal height-one points accumulating at it. -/
@[dart_metaproperty]
theorem not_MP_14_P_134.{u} : ¬ MP_14.{u} P_134 :=
  PowerSeriesOf.not_MP_14.{0, u}
    (⟨RingEquiv.refl _⟩ : PowerSeriesOf (PowerSeries R_100247.NagataDVR.V) R_100247.NagataDVR.V)
    (P_134.ulift_iff.mpr ⟨inferInstance, R_100247.NagataDVR.isJ2⟩)
    (fun h => (fun ⟨_, h⟩ => R_100247.NagataDVR.not_isJ2_powerSeries h) (P_134.ulift_iff.mp h))

end DartLean
