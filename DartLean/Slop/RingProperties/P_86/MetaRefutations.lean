module

public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.Slop.Rings.R_165.Properties
public import DartLean.Slop.PI.JensenJondrupCenter
public import DartLean.Slop.Rings.R_100003.Def
public import DartLean.Slop.Rings.R_100192.Def
public import DartLean.Slop.Rings.R_100235.Def
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.RingProperties.P_85.Meta
public import DartLean.Slop.Triangular.TriangularCorner

@[expose] public section

/-! # Hand-written refutations for `P_86` -/

namespace DartLean

/-- `PROP_000086` (Goldie) is **not** inherited by centres (`METAPROP_000010`):
Jensen–Jøndrup-type witness `R = {[[a, b, c], [0, s a, 0], [0, 0, a]]} ⊆ M₃(ℚ(t₀, t₁, …))`
(`s : tᵢ ↦ tᵢ₊₁`) is left Artinian, hence has `P_86`, while its centre `{a + c v : s a = a}`
does not: `Z(R)` has infinite uniform dimension (`not_P_85_Z`).
See `DartLean/Slop/PI/JensenJondrupCenter.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_86.{u} : ¬ MP_10.{u} P_86 :=
  JensenJondrupCenter.not_MP_10_of JensenJondrupCenter.P_86_left_R
    JensenJondrupCenter.not_P_86_Z

/-- **Arbitrary corners — REFUTED** (`METAPROP_000007`, DaRT-unrecorded).  Let `E` be the universal
field of fractions of `RING_000165 = ℚ⟨x, y⟩` and `T = [[E, E], [0, ℚ⟨x, y⟩]]`.  `T` is left
Goldie (`R_100003.P_86_left`: uniform dimension `2`, and ACC on left annihilators as a
subring of `M₂(E)`), but its corner `E₂₂ T E₂₂ ≅ ℚ⟨x, y⟩` is not (`not_P_86_left_R_165`). -/
@[dart_metaproperty]
theorem not_MP_7_P_86.{u} : ¬ MP_7.{u} P_86 := by
  obtain ⟨K, _, hK⟩ := NonOreDomain.exists_divisionRing_subringOf_freeAlgebra ℚ (Fin 2)
  obtain ⟨ι, hι⟩ := (show SubringOf R_165 K from hK)
  let _ : Module R_165ᵐᵒᵖ K := Module.compHom K (RingHom.op ι)
  have : SMulCommClass K R_165ᵐᵒᵖ K :=
    ⟨fun a b x => (mul_assoc a x (ι b.unop)).symm⟩
  have hs : ∀ (b : R_165) (x : K), (MulOpposite.op b : R_165ᵐᵒᵖ) • x = x * ι b :=
    fun _ _ => rfl
  exact (Triangular.cornerOf_B (A := K) (B := R_165) (N := K)).not_MP_7
    (P_86.ulift_iff.mpr (R_100003.P_86_left ι hs hι))
    (fun h => not_P_86_left_R_165 (P_86.ulift_iff.mp h))

section

universe u
variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)

/-! ### `MP_11` (locality) is **FALSE** for `P_86` -/

/-- **Being a Goldie ring is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000086`).

Via the finite-stalk engine: every stalk of `BooleanWitness` is `𝔽₂`, which has finite uniform
dimension (only `⊥`, `⊤` as submodules) and — being finite — trivially satisfies ACC on
annihilator ideals.  But `BooleanWitness` already fails the *first* conjunct: the principal ideals
`(e_n)` form an infinite independent family of nonzero ideals (see `not_MP_11_P_85`).

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_86 : ¬ MP_11 P_86 := by
  refine not_MP_11_of_boolean_witness_finite BooleanWitness.boolean ?_ ?_
  · intro K _ hK hfin
    let _ : Field K := hK.toField
    have hfid : Finite (Ideal K) :=
      Finite.of_injective (fun I : Ideal K => (I : Set K)) SetLike.coe_injective
    refine ⟨?_, inferInstance⟩
    rintro ⟨f, hne, hind⟩
    have h1 : f 1 = ⊤ := (Ideal.eq_bot_or_top (f 1)).resolve_left (hne 1)
    have hle : f 0 ≤ ⨆ j, ⨆ _ : j ≠ 1, f j :=
      le_iSup₂ (f := fun j (_ : j ≠ 1) => f j) 0 (by decide)
    have hd := disjoint_iff.mp (hind 1)
    rw [h1, top_inf_eq] at hd
    exact hne 0 (le_bot_iff.mp (hd ▸ hle))
  · intro h
    refine h.1 ⟨fun n => Ideal.span {booleanWitnessIdem n}, booleanWitnessIdem_span_ne_bot, ?_⟩
    intro i
    have hsup : (⨆ j, ⨆ _ : j ≠ i, Ideal.span {booleanWitnessIdem j}) ≤
        booleanWitnessCoord i := by
      refine iSup₂_le fun j hj => ?_
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (booleanWitnessIdem_mem_coord hj))
    exact Disjoint.mono_right hsup
      (disjoint_iff.mpr (booleanWitnessIdem_span_inf_coord_eq_bot i))

/-- A finite ring is Goldie: both conjuncts hold because the relevant lattices are finite. -/
theorem P_86_of_finite {R : Type u} [Ring R] [Finite R] : P_86.left R := by
  refine ⟨P_85_of_finite, ?_⟩
  have _ : Finite (Ideal R) :=
    Finite.of_injective (fun I : Ideal R => (I : Set R)) SetLike.coe_injective
  exact (inferInstance :
    WellFoundedGT {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X})

/-- **`∏_{n ∈ ℕ} 𝔽₂` is not Goldie** — it already fails the finite-uniform-dimension conjunct. -/
theorem not_P_86_booleanWitness : ¬ P_86.left BooleanWitness.{u} := fun h =>
  not_P_85_booleanWitness h.1

/-- **Arbitrary products — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_6_P_86 : ¬ MP_6.{u} P_86 :=
  not_MP_6_of_booleanWitness (P_86_of_finite (R := F2Witness.{u})) not_P_86_booleanWitness

end

/-- `PROP_000086` (Goldie) does not pass to adic completions (`METAPROP_000013`).
Witness (`DartLean/Slop/Rings/R_100192/Def.lean`): `R = ℤ[X_n : n ∈ ℕ]` is a UFD domain, so it
has `P_86`; along `I = ker(f ↦ (f(δ_m))_m : R → ℤ^ℕ)` the variables are orthogonal idempotents
modulo `I`, which lift to infinitely many nonzero orthogonal idempotents of `R̂_I`, and those kill
`P_86`. -/
@[dart_metaproperty]
theorem not_MP_13_P_86.{u} : ¬ MP_13.{u} P_86 := fun h => by
  obtain ⟨g, hg, h0⟩ := R_100192.exists_orthogonal.{u}
  exact R_100192.not_P_86 hg h0 (h _ R_100192.ker_evalDelta_ne_top R_100192.P_86_left_mvPolynomial)

/-- **Polynomial rings — REFUTED** (`METAPROP_000012`, DaRT-unrecorded).  Witness
`R_100235.R = D ⊕ 𝔪⁴ ⊕ (D³ × 𝔽₂)` over `D = 𝔽₂[X₀, X₁, …]`: a commutative Goldie ring
(`R_100235.P_86_R`) whose polynomial ring is not Goldie (`R_100235.not_P_86_polynomial`:
`ψ_k φ_i = 0 ⇔ i ≠ k`, so `R[X]` has no ACC on annihilators).  A much smaller witness for the
theorem of J. W. Kerr, *The polynomial ring over a Goldie ring need not be a Goldie ring*,
J. Algebra **134** (1990) 344–352.  See `DartLean/Slop/Rings/R_100235/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_12_P_86.{u} : ¬ MP_12.{u} P_86 :=
  PolynomialRingOf.not_MP_12 (A := Polynomial R_100235.R) (B := R_100235.R)
    ⟨RingEquiv.refl _⟩ (P_86.ulift_iff.mpr R_100235.P_86_R)
    (fun h => R_100235.not_P_86_polynomial (P_86.ulift_iff.mp h))

/-- **Power series rings — REFUTED** (`METAPROP_000014`, DaRT-unrecorded), with the same witness
as `not_MP_12_P_86`: the polynomials `φ_i`, `ψ_k` viewed in `R⟦X⟧` still satisfy
`ψ_k φ_i = 0 ⇔ i ≠ k` (`R_100235.not_P_86_powerSeries`). -/
@[dart_metaproperty]
theorem not_MP_14_P_86.{u} : ¬ MP_14.{u} P_86 :=
  PowerSeriesOf.not_MP_14 (A := PowerSeries R_100235.R) (B := R_100235.R)
    ⟨RingEquiv.refl _⟩ (P_86.ulift_iff.mpr R_100235.P_86_R)
    (fun h => R_100235.not_P_86_powerSeries (P_86.ulift_iff.mp h))

end DartLean
