module

public import DartLean.Slop.RingProperties.P_39.Meta
public import DartLean.Slop.Rings.R_35.Properties
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Localization.LocalizationBouquet
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Framework.LocalMetaProperty


@[expose] public section

/-! # Hand-written refutations for `P_39` -/

namespace DartLean

/-- `NoZeroDivisors` for the universe lift of Shepherdson's domain `RING_000035`. -/
theorem noZeroDivisors_ulift_R_35 : NoZeroDivisors (ULift.{u} R_35) :=
  have : IsDomain R_35 := DartLean.R_35.Norm.isDomain
  Function.Injective.noZeroDivisors ULift.down ULift.down_injective rfl (fun _ _ => rfl)

/-- **Matrix rings — REFUTED**, on Shepherdson's domain `RING_000035`: its `2 × 2` matrices
`DartLean.R_35.Cop.Am`, `DartLean.R_35.Cop.Bm` satisfy `A B = 1 ≠ B A` (`A_mul_B_35`, `B_mul_A_35_ne_one`), so
`not_MP_2_P_39_of_matrix_mul_eq_one` applies (transported to `ULift R_35` to land in `Type u`). -/
@[dart_metaproperty]
theorem not_MP_2_P_39.{u} : ¬ MP_2.{u} P_39 := by
  have := noZeroDivisors_ulift_R_35.{u}
  let e : R_35 ≃+* ULift.{u} R_35 := ULift.ringEquiv.symm
  refine not_MP_2_P_39_of_matrix_mul_eq_one (R := ULift.{u} R_35) (n := 2) two_pos
    (A := e.mapMatrix DartLean.R_35.Cop.Am) (B := e.mapMatrix DartLean.R_35.Cop.Bm) ?_ ?_
  · rw [← map_mul, DartLean.R_35.Cop.Am_mul_Bm, map_one]
  · rw [← map_mul, ← map_one e.mapMatrix]
    exact fun h => B_mul_A_35_ne_one (e.mapMatrix.injective h)

/-- `PROP_000039` (orthogonally finite) does not pass to localizations (`METAPROP_000009`).
Witness: `A = {f ∈ ∏_ℕ ℤ : all f i of the same parity}` has only the idempotents `0, 1`
(`LocBouquet.P_39_A`), while in `A[1/(2, 2, …)]` the elements `(2 δ_n)/σ` form an infinite
orthogonal family of nonzero idempotents (`LocBouquet.not_P_39_T`). -/
@[dart_metaproperty]
theorem not_MP_9_P_39.{u} : ¬ MP_9.{u} P_39 :=
  LocBouquet.localizationOf.not_MP_9 (P_39.ulift_iff.mpr LocBouquet.P_39_A)
    (fun h => LocBouquet.not_P_39_T (P_39.ulift_iff.mp h))

section

universe u

/-! ### `MP_11` (locality) is **FALSE** for `P_39` -/

/-- **Having no infinite set of orthogonal idempotents is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000039`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  In a field a nonzero idempotent is `1`, so
two orthogonal nonzero idempotents would give `1 = 1 * 1 = 0`.  But `BooleanWitness` carries the
infinite orthogonal family `e_n = Pi.single n 1`
(`booleanWitnessIdem_orthogonalIdempotents`), all nonzero.

This is the most direct witness in the whole column: the family of stalks is indexed by *primes*,
and `∏_ℕ 𝔽₂` has infinitely many, none of which sees more than one coordinate.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_39 : ¬ MP_11 P_39 := by
  refine not_MP_11_of_boolean_witness BooleanWitness.boolean ?_ ?_
  · intro K _ hK
    let _ : Field K := hK.toField
    rintro ⟨e, horth, hne⟩
    have h0 : e 0 = 1 :=
      (IsIdempotentElem.iff_eq_zero_or_one.mp (horth.idem 0)).resolve_left (hne 0)
    have h1 : e 1 = 1 :=
      (IsIdempotentElem.iff_eq_zero_or_one.mp (horth.idem 1)).resolve_left (hne 1)
    have hz : e 0 * e 1 = 0 := horth.ortho (by decide)
    rw [h0, h1, one_mul] at hz
    exact one_ne_zero hz
  · exact fun h => h ⟨booleanWitnessIdem, booleanWitnessIdem_orthogonalIdempotents,
      booleanWitnessIdem_ne_zero⟩

/-- A field has no idempotents besides `0` and `1`, so a nonzero orthogonal family would have to
consist of copies of `1`, which are not orthogonal to each other. -/
theorem P_39_f2Witness : P_39.left F2Witness.{u} := by
  rintro ⟨e, horth, hne⟩
  have h0 : e 0 = 1 :=
    (IsIdempotentElem.iff_eq_zero_or_one.mp (horth.idem 0)).resolve_left (hne 0)
  have h1 : e 1 = 1 :=
    (IsIdempotentElem.iff_eq_zero_or_one.mp (horth.idem 1)).resolve_left (hne 1)
  have hz : e 0 * e 1 = 0 := horth.ortho (by decide)
  rw [h0, h1, one_mul] at hz
  exact one_ne_zero hz

/-- **Arbitrary products — REFUTED.**  Every field is orthogonally finite, but `∏_{n ∈ ℕ} 𝔽₂`
carries the infinite orthogonal family of coordinate idempotents `Pi.single n 1`
(`booleanWitnessIdem`). -/
@[dart_metaproperty]
theorem not_MP_6_P_39 : ¬ MP_6.{u} P_39 :=
  not_MP_6_of_booleanWitness P_39_f2Witness
    (fun h => h ⟨booleanWitnessIdem, booleanWitnessIdem_orthogonalIdempotents,
      booleanWitnessIdem_ne_zero⟩)

end

open AdicCompletion AdicCompletionEngines in
/-- **`MP_13` (adic completion) fails for `P_39`** (orthogonally finite), DART-unrecorded.
`R = ℤ[Xᵢ : i ∈ ℕ]` is a domain (so orthogonally finite).  Let
`φ : R → ∏_ℕ ℤ`, `Xᵢ ↦ eᵢ` and `I = ker φ`.  In `R ⧸ I` the `Xᵢ` are nonzero orthogonal
idempotents; idempotents lift uniquely from `R ⧸ I` to `R̂`
(`exists_isIdempotentElem_evalOneₐ_eq`, `eq_zero_of_isIdempotentElem_of_evalOneₐ_eq_zero`), so
the `I`-adic completion has infinitely many nonzero orthogonal idempotents. -/
@[dart_metaproperty]
theorem not_MP_13_P_39 : ¬ MP_13.{u} P_39 := by
  intro hmp
  let R := MvPolynomial (ULift.{u} ℕ) ℤ
  let φ : R →+* (ULift.{u} ℕ → ℤ) :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) fun i => Pi.single i 1
  have hφX : ∀ i, φ (MvPolynomial.X i) = Pi.single i 1 := fun i => MvPolynomial.eval₂Hom_X' ..
  set I := RingHom.ker φ
  have hR : P_39.left R := by
    rintro ⟨e, he, hne⟩
    have h0 : e 0 = 1 :=
      (eq_zero_or_one_of_isIdempotentElem_of_noZeroDivisors (he.idem 0)).resolve_left (hne 0)
    have h1 : e 1 = 1 :=
      (eq_zero_or_one_of_isIdempotentElem_of_noZeroDivisors (he.idem 1)).resolve_left (hne 1)
    have : e 0 * e 1 = 0 := he.ortho (show (0 : ℕ) ≠ 1 by omega)
    rw [h0, h1, one_mul] at this
    exact one_ne_zero this
  have hmk : ∀ a b : R, (Ideal.Quotient.mk I a = Ideal.Quotient.mk I b ↔ φ a = φ b) := by
    intro a b
    rw [Ideal.Quotient.eq, RingHom.mem_ker, _root_.map_sub, sub_eq_zero]
  have hidem : ∀ i, IsIdempotentElem (Ideal.Quotient.mk I (MvPolynomial.X i)) := fun i => by
    rw [IsIdempotentElem, ← _root_.map_mul, hmk, _root_.map_mul, hφX]
    ext j; by_cases h : j = i <;> simp [h]
  choose e he hee using fun i => exists_isIdempotentElem_evalOneₐ_eq I (hidem i)
  apply P_39.well_defined (NCAdicCompletion.equivAdicCompletion I) (hmp I (RingHom.ker_ne_top φ) hR)
  refine ⟨fun n => e ⟨n⟩, ⟨fun n => he _, fun m n hmn => ?_⟩, fun n hn => ?_⟩
  · refine eq_zero_of_isIdempotentElem_of_evalOneₐ_eq_zero I ((he _).mul (he _)) ?_
    rw [_root_.map_mul, hee, hee, ← _root_.map_mul, ← _root_.map_zero (Ideal.Quotient.mk I), hmk,
      _root_.map_mul, hφX, hφX, _root_.map_zero]
    ext j
    by_cases h : j = ⟨m⟩
    · subst h; simp [show (⟨m⟩ : ULift ℕ) ≠ ⟨n⟩ from fun h => hmn (by cases h; rfl)]
    · simp [h]
  · have := congrArg (evalOneₐ I) hn
    rw [hee, _root_.map_zero, ← _root_.map_zero (Ideal.Quotient.mk I), hmk, hφX,
      _root_.map_zero] at this
    have := congrFun this ⟨n⟩
    simp at this

end DartLean
