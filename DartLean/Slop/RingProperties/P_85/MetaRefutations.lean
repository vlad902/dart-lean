module

public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.Rings.R_165.P_generated
public import DartLean.Slop.PI.JensenJondrupCenter
public import DartLean.Slop.Rings.R_100175.Def
public import DartLean.Slop.RingProperties.P_85.Meta
public import DartLean.Slop.Rings.R_100003.Def
public import DartLean.Slop.Rings.R_100086.Def
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Triangular.TriangularCorner

@[expose] public section

/-! # Hand-written refutations for `P_85` -/

namespace DartLean

/-- `PROP_000085` (finite uniform dimension) is **not** inherited by centres (`METAPROP_000010`):
Jensen–Jøndrup-type witness `R = {[[a, b, c], [0, s a, 0], [0, 0, a]]} ⊆ M₃(ℚ(t₀, t₁, …))`
(`s : tᵢ ↦ tᵢ₊₁`) is left Artinian, hence has `P_85`, while its centre `{a + c v : s a = a}`
does not: the principal ideals `Z(R)·(t₀ⁿ v)` are independent (`not_P_85_Z`).
See `DartLean/Slop/PI/JensenJondrupCenter.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_85.{u} : ¬ MP_10.{u} P_85 :=
  JensenJondrupCenter.not_MP_10_of JensenJondrupCenter.P_85_left_R
    JensenJondrupCenter.not_P_85_Z

/-- `PROP_000085` (finite uniform dimension) is **not** inherited by localizations
(`METAPROP_000009`): `R = A ⋉ E` with `A = {f ∈ ∏_ℕ ℤ : fᵢ ≡ f₀ mod 2}` and `E` countably many
Prüfer `2`-groups amalgamated along their socle is **uniform** (hence `P_85`), while
`R[1/(σ, 0)]`, `σ = (2, 2, …)`, has infinitely many orthogonal nonzero idempotents.
See `DartLean/Slop/Rings/R_100175/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_85.{u} : ¬ MP_9.{u} P_85 :=
  R_100175.localizationOf.not_MP_9 (P_85.ulift_iff.mpr R_100175.P_85_left_R)
    (fun h => R_100175.not_P_85_left_T (P_85.ulift_iff.mp h))

section

universe u

/-! ### `MP_11` (locality) is **FALSE** for `P_85` -/

/-- **Finite uniform (Goldie) dimension is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000085`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  A field has only the submodules `⊥`, `⊤`,
so an infinite independent family of nonzero ones is impossible.  But in `BooleanWitness` the
principal ideals `(e_n)` are an infinite independent family of nonzero ideals: each
`⨆_{j ≠ i} (e_j)` lands inside the coordinate annihilator `booleanWitnessCoord i`, which meets
`(e_i)` in `⊥` (`booleanWitnessIdem_span_inf_coord_eq_bot`).

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_85 : ¬ MP_11 P_85 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK
    let _ : Field K := hK.toField
    rintro ⟨f, hne, hind⟩
    have h1 : f 1 = ⊤ := (Ideal.eq_bot_or_top (f 1)).resolve_left (hne 1)
    have hle : f 0 ≤ ⨆ j, ⨆ _ : j ≠ 1, f j :=
      le_iSup₂ (f := fun j (_ : j ≠ 1) => f j) 0 (by decide)
    have hd := disjoint_iff.mp (hind 1)
    rw [h1, top_inf_eq] at hd
    exact hne 0 (le_bot_iff.mp (hd ▸ hle))
  · intro h
    refine h ⟨fun n => Ideal.span {booleanWitnessIdem n}, booleanWitnessIdem_span_ne_bot, ?_⟩
    intro i
    have hsup : (⨆ j, ⨆ _ : j ≠ i, Ideal.span {booleanWitnessIdem j}) ≤
        booleanWitnessCoord i := by
      refine iSup₂_le fun j hj => ?_
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (booleanWitnessIdem_mem_coord hj))
    exact Disjoint.mono_right hsup
      (disjoint_iff.mpr (booleanWitnessIdem_span_inf_coord_eq_bot i))

/-- **Arbitrary products — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_6_P_85 : ¬ MP_6.{u} P_85 :=
  not_MP_6_of_booleanWitness (P_85_of_finite (R := F2Witness.{u})) not_P_85_booleanWitness

end

/-- **Arbitrary corners — REFUTED** (`METAPROP_000007`, DaRT-unrecorded).  With `E` the universal
field of fractions of `RING_000165 = ℚ⟨x, y⟩`, `T = [[E, E], [0, ℚ⟨x, y⟩]]` has left uniform
dimension `2` (`R_100003.P_85_left`), but its corner `E₂₂ T E₂₂ ≅ ℚ⟨x, y⟩` has
infinite uniform dimension (`not_P_85_left_R_165`).  Same witness as `not_MP_7_P_86`. -/
@[dart_metaproperty]
theorem not_MP_7_P_85.{u} : ¬ MP_7.{u} P_85 := by
  obtain ⟨K, _, hK⟩ := NonOreDomain.exists_divisionRing_subringOf_freeAlgebra ℚ (Fin 2)
  obtain ⟨ι, hι⟩ := (show SubringOf R_165 K from hK)
  let _ : Module R_165ᵐᵒᵖ K := Module.compHom K (RingHom.op ι)
  have : SMulCommClass K R_165ᵐᵒᵖ K :=
    ⟨fun a b x => (mul_assoc a x (ι b.unop)).symm⟩
  have hs : ∀ (b : R_165) (x : K), (MulOpposite.op b : R_165ᵐᵒᵖ) • x = x * ι b :=
    fun _ _ => rfl
  refine (Triangular.cornerOf_B (A := K) (B := R_165) (N := K)).not_MP_7
    (P_85.ulift_iff.mpr (R_100003.P_85_left fun b x hb hx => ?_))
    (fun h => not_P_85_left_R_165 (P_85.ulift_iff.mp h))
  rw [hs]
  exact mul_ne_zero hx ((map_ne_zero_iff ι hι).mpr hb)

/-- **Power series rings — REFUTED** (`METAPROP_000014`, DART-unrecorded).  The idealization
`R = ℚ[y] ⋉ (ℚ[y, y⁻¹] ⧸ ℚ[y])` is uniform, but in `R⟦X⟧` the principal ideals generated by
`V_r = Σ_t (0, y^{-(t+1)}) X^{r t}` (`r ≥ 1`) are independent, so `R⟦X⟧` has infinite uniform
dimension.  See `DartLean/Slop/Rings/R_100086/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_14_P_85.{u} : ¬ MP_14.{u} P_85 :=
  R_100086.powerSeriesOf.not_MP_14 (P_85.ulift_iff.mpr R_100086.P_85_left_R)
    (fun h => R_100086.not_P_85_left_RX (P_85.ulift_iff.mp h))

end DartLean
