module

public import DartLean.RingProperties.P_160.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Completion.RegularCompletionIdeal

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_160` ("discrete valuation ring")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000160`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000160`).

`PROP_000160` ("discrete valuation ring") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_160.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_160 : MP_10 P_160 := MP_10_of_isMulCommutative P_160 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000160`).

`PROP_000160` ("discrete valuation ring") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_160.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_160 : MP_8 P_160 := MP_8_of_isMulCommutative P_160 fun ⟨h, _⟩ ↦ h

/-! ### Products (`MP_5`/`MP_6`) — **FALSE**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000160`). -/

/-- **A discrete valuation ring in `Type u`**: `(ULift ℚ)⟦X⟧`.

The standing witness `QWitness = ULift ℚ` will not serve here — Mathlib's
`IsDiscreteValuationRing` demands `maximalIdeal ≠ ⊥`, so no field is a DVR — and `ℤ_[p]` lives in
`Type 0` only.  Power series fix both problems at once: `PowerSeries R : Type u` whenever
`R : Type u`, and Mathlib supplies `IsDiscreteValuationRing k⟦X⟧` for every field `k`. -/
theorem P_160_qPowerSeries : P_160.left PiDomainObstruction.QPowerSeries.{u} :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-! ### Polynomial rings (`METAPROP_000012`) and power series rings (`METAPROP_000014`) —
**REFUTED**

DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` have no record for `PROP_000160`).  Both are **false**, and for the *same* reason: a discrete valuation ring has
exactly one nonzero prime ideal, while both `R[X]` and `R⟦X⟧` have at least two as soon as `R`
itself is not a field.

Concretely, for a DVR `R` (say `R = (ULift ℚ)⟦t⟧`, `P_160_qPowerSeries`): `span {X}` is a nonzero
prime of `R[X]` (resp. `R⟦X⟧`), because the evaluation-at-`0` map (resp. `constantCoeff`) is a
surjection onto the domain `R` with `X` in its kernel.  If `R[X]` were a DVR, uniqueness of the
nonzero prime (`IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime`) would force
`span {X} = maximalIdeal R[X]`, hence `R ≅ R[X] ⧸ span {X}` would be a *field* — but a DVR is
never a field (`IsDiscreteValuationRing.not_isField`).  Classically this is just the statement
`dim R[X] = dim R⟦X⟧ = 2` for a DVR `R` (Matsumura, *Commutative Ring Theory*, Thm. 15.4 for the
polynomial case; `k⟦t, X⟧` is the standard 2-dimensional regular local ring).

The engines below are stated for a general domain and are reused verbatim by `P_161`. -/

/-- **A ring with a proper nonzero prime kernel onto a non-field is not a DVR.**  If `π : A →+* B`
is surjective with `B` a domain that is not a field, and `ker π ≠ ⊥`, then `A` is not a discrete
valuation ring: `ker π` and `maximalIdeal A` would both be nonzero primes, hence equal by
`IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime`, making `ker π` maximal and therefore
`B ≅ A ⧸ ker π` a field. -/
theorem not_isDiscreteValuationRing_of_surjective {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] (π : A →+* B) (hπ : Function.Surjective π)
    (hker : RingHom.ker π ≠ ⊥) (hB : ¬ IsField B) : ¬ IsDiscreteValuationRing A := by
  intro hA
  obtain ⟨-, P, -, huniq⟩ := (IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime A).mp hA
  have hkerP : RingHom.ker π = P := huniq _ ⟨hker, RingHom.ker_isPrime π⟩
  have hmaxP : IsLocalRing.maximalIdeal A = P :=
    huniq _ ⟨IsDiscreteValuationRing.not_a_field A, Ideal.IsMaximal.isPrime inferInstance⟩
  have hmax : (RingHom.ker π).IsMaximal := by
    rw [hkerP, ← hmaxP]; exact IsLocalRing.maximalIdeal.isMaximal A
  let : Field (A ⧸ RingHom.ker π) := Ideal.Quotient.field _
  exact hB ((RingHom.quotientKerEquivOfSurjective hπ).symm.toMulEquiv.isField
    (Field.toIsField (A ⧸ RingHom.ker π)))

/-- **`R[X]` is never a discrete valuation ring** for a domain `R` that is not a field: evaluation
at `0` is a surjection `R[X] →+* R` with `X` in its kernel. -/
theorem not_isDiscreteValuationRing_polynomial (R : Type*) [CommRing R] [IsDomain R]
    (hR : ¬ IsField R) : ¬ IsDiscreteValuationRing (Polynomial R) := by
  refine not_isDiscreteValuationRing_of_surjective (Polynomial.evalRingHom (0 : R))
    (fun r => ⟨Polynomial.C r, by simp⟩) (fun hker => ?_) hR
  have hX : (Polynomial.X : Polynomial R) ∈ RingHom.ker (Polynomial.evalRingHom (0 : R)) := by
    simp [RingHom.mem_ker]
  rw [hker, Ideal.mem_bot] at hX
  exact Polynomial.X_ne_zero hX

/-- **`R⟦X⟧` is never a discrete valuation ring** for a domain `R` that is not a field:
`constantCoeff` is a surjection `R⟦X⟧ →+* R` with `X` in its kernel.  (For `R` a *field* this is
of course false — `k⟦X⟧` is the archetypal DVR.) -/
theorem not_isDiscreteValuationRing_powerSeries (R : Type*) [CommRing R] [IsDomain R]
    (hR : ¬ IsField R) : ¬ IsDiscreteValuationRing (PowerSeries R) := by
  refine not_isDiscreteValuationRing_of_surjective (PowerSeries.constantCoeff (R := R))
    (fun r => ⟨PowerSeries.C r, by simp⟩) (fun hker => ?_) hR
  have hX : (PowerSeries.X : PowerSeries R) ∈ RingHom.ker (PowerSeries.constantCoeff (R := R)) := by
    simp [RingHom.mem_ker]
  rw [hker, Ideal.mem_bot] at hX
  exact PowerSeries.X_ne_zero hX

/-- **`MP_11` ("is local") is TRUE for `P_160` (DVR), vacuously.** DaRT-unrecorded. The stalk at a
minimal prime is zero-dimensional, and a zero-dimensional domain is a field, never a DVR
(`MP_11_of_not_isField`). -/
@[dart_metaproperty]
theorem MP_11_P_160 : MP_11 P_160 :=
  MP_11_of_not_isField fun {K} _ h => by
    obtain ⟨_, hdom, _⟩ := h
    exact ⟨hdom, IsDiscreteValuationRing.not_isField K⟩

/-- **`MP_13` (adic completion) is TRUE for `P_160` (DVR).**  DaRT-unrecorded.
`I = ⊥` gives `R̂ ≅ R`.  Otherwise `R̂` is a regular local ring
(`isRegularLocalRing_adicCompletion_of_ne_top`), hence a Noetherian local domain; its maximal ideal
is `𝔪R̂ = (ϖ)` (`AdicCompletion.isMaximal_map_of_le`), and `ϖ ≠ 0` in `R̂` since a Noetherian
domain is `I`-adically Hausdorff (Krull).  A Noetherian local domain, not a field, with principal
maximal ideal is a DVR (`IsDiscreteValuationRing.TFAE`). -/
@[dart_metaproperty]
theorem MP_13_P_160 : MP_13 P_160 := by
  intro R _ I _ hI hP
  have := hP.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine P_160.well_defined (NCAdicCompletion.equivAdicCompletion I).symm ?_
  have hP' := hP
  obtain ⟨_, hdom, hdvr⟩ := hP'
  rcases eq_or_ne I ⊥ with rfl | hbot
  · exact P_160.well_defined (AdicCompletion.ofAlgEquiv (⊥ : Ideal R)).toRingEquiv hP
  let S := AdicCompletion I R
  have : IsRegularLocalRing S := isRegularLocalRing_adicCompletion_of_ne_top I hI
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hIm : I ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hI
  have hmax := AdicCompletion.isMaximal_map_of_le I (IsLocalRing.maximalIdeal R) hIm
    (Ideal.fg_of_isNoetherianRing I)
  have hmeq : IsLocalRing.maximalIdeal S = (IsLocalRing.maximalIdeal R).map (algebraMap R S) :=
    (IsLocalRing.eq_maximalIdeal hmax).symm
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hspan : IsLocalRing.maximalIdeal S = Ideal.span {algebraMap R S ϖ} := by
    rw [hmeq, hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have hne : algebraMap R S ϖ ≠ 0 := by
    rw [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    intro h0
    have : IsHausdorff I R := IsHausdorff.of_isDomain I hI
    exact hϖ.ne_zero (AdicCompletion.of_injective I R (h0.trans (map_zero _).symm))
  have hnf : ¬ IsField S := by
    intro hf
    apply hne
    have : IsLocalRing.maximalIdeal S = ⊥ := (IsLocalRing.isField_iff_maximalIdeal_eq).mp hf
    have hm : algebraMap R S ϖ ∈ IsLocalRing.maximalIdeal S :=
      hspan ▸ Ideal.mem_span_singleton_self _
    rwa [this, Ideal.mem_bot] at hm
  have hpr : (IsLocalRing.maximalIdeal S).IsPrincipal := ⟨⟨_, hspan⟩⟩
  exact ((IsDiscreteValuationRing.TFAE S hnf).out 1 5).mpr hpr

end DartLean
