module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_125.Def
public import DartLean.Slop.Framework.QuotientCorrespondence
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerCommQuotient
public import DartLean.Slop.Framework.LocalStalkEngines

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_125` (Jacobson ring)

DART records `MP_4` (quotients), `MP_12` (polynomial rings) and `MP_15` (finitely generated
algebras) for `PROP_000125`. All three are exactly Mathlib's own theory of `IsJacobsonRing`
(`Mathlib/RingTheory/Jacobson/Ring.lean`), which already supplies:

* `isJacobsonRing_quotient` — the quotient of a Jacobson ring is Jacobson (no properness
  hypothesis on the ideal is even needed: for `I = ⊤` the quotient is the trivial ring, which is
  vacuously Jacobson);
* the anonymous `instance [IsJacobsonRing R] : IsJacobsonRing R[X]` (equivalently
  `Polynomial.isJacobsonRing_polynomial_iff_isJacobsonRing`);
* `isJacobsonRing_of_finiteType` — a finite-type algebra over a Jacobson ring is Jacobson (this
  is essentially the Nullstellensatz-style content, via `MvPolynomial.isJacobsonRing`).

`MP_4`'s `TwoSidedIdeal.ringConQuotientRingEquiv` (`DartLean/Slop/Framework/QuotientCorrespondence.lean`)
identifies the `RingCon`-quotient `MP_4` is stated with, `I.ringCon.Quotient`, with the ordinary
`Ideal.Quotient` `R ⧸ I.asIdeal` that `isJacobsonRing_quotient` is about. -/

@[dart_metaproperty]
theorem MP_4_P_125 : MP_4 P_125 := by
  dsimp [MP_4, P_125, RingProperty.left]
  intro R _ I _ h
  obtain ⟨hcomm, hJac⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsJacobsonRing (R ⧸ I.asIdeal) := isJacobsonRing_quotient
  exact P_125.well_defined (TwoSidedIdeal.ringConQuotientRingEquiv I).symm ⟨inferInstance, this⟩

@[dart_metaproperty]
theorem MP_12_P_125 : MP_12 P_125 := by
  dsimp [MP_12, P_125, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, hJac⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨inferInstance, inferInstance⟩

@[dart_metaproperty]
theorem MP_15_P_125 : MP_15 P_125 := by
  dsimp [MP_15, P_125, RingProperty.left]
  intro R _ A _ _ _ _ h
  obtain ⟨hcomm, hJac⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := R) (B := A)
  exact ⟨inferInstance, this⟩

/-- **`PROP_000125` holds on the zero ring.**  `IsJacobsonRing` unfolds to a condition on every
radical ideal, and a subsingleton ring has exactly one ideal, so it holds by `Subsingleton.elim`
— feeds `MP_7_P_125` below now that `MP_15` requires `Nontrivial A` and can no longer reach this
case itself. -/
theorem P_125_of_subsingleton {R : Type u} [Ring R] (hR : Subsingleton R) : P_125 R := by
  have _ : IsMulCommutative R := ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨inferInstance, ⟨fun I _ => Subsingleton.elim _ _⟩⟩

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000125`).

`PROP_000125` ("Jacobson") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_125.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_125 : MP_10 P_125 := MP_10_of_isMulCommutative P_125 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000125`).

`PROP_000125` ("Jacobson") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_125.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_125 : MP_8 P_125 := MP_8_of_isMulCommutative P_125 fun ⟨h, _⟩ ↦ h

/-- **Arbitrary corners.**  DART-unrecorded (`METAPROP_000007` has no record for `PROP_000125`).

Unlike `MP_8`, `MP_7` is *not* vacuous here: it allows non-full idempotents, in particular
`e = 0`, whose corner is the zero ring.  But `PROP_000125` holds vacuously on the zero ring
(`IsJacobsonRing` of a subsingleton), so the `e = 0` refutation of `DartLean/Slop/Matrix/CornerZero.lean`
does not apply and there is real content to prove.

The content is exactly `MP_4`/`MP_15`: `PROP_000125` is `commutative_only`, so `P_125.left R`
already forces `R` commutative, and for a commutative `R` the corner `eRe` *is* the quotient
`R ⧸ (1 - e)` (`Corner.commQuotientEquiv`, `DartLean/Slop/Matrix/CornerCommQuotient.lean`) — the
complementary idempotent generates the kernel of the Peirce projection `x ↦ e * x * e`, which is
a surjective ring hom once `e` is central.  So `MP_7_P_125` is `MP_15_P_125`
(`isJacobsonRing_of_finiteType`) read at the finite-type algebra `R ⧸ (1 - e)`; no properness
hypothesis is needed anywhere, which is what makes the degenerate `e = 0` case go through — via
the separate `P_125_of_subsingleton` fact below, since `MP_15` itself now requires `Nontrivial A`
and can no longer reach that case. -/
@[dart_metaproperty]
theorem MP_7_P_125 : MP_7 P_125 :=
  MP_7_of_MP_15_of_isMulCommutative P_125 (fun ⟨h, _⟩ ↦ h) P_125_of_subsingleton MP_15_P_125

/-! ## Products (`MP_5`/`MP_6`) -/

/-- **Finite products — TRUE.**  DART-unrecorded (`METAPROP_000005` has no record for
`PROP_000125`).

By `isJacobsonRing_iff_prime_eq` it is enough to check `P.jacobson = P` at every prime `P` of
`∏ᵢRᵢ`.  Finiteness gives an index `j` with `Pi.single j 1 ∉ P`
(`PiSpec.exists_idem_notMem`), and then `P = (Pi.evalRingHom R j)⁻¹ 𝔭` for the prime
`𝔭 = P.map (Pi.evalRingHom R j)` (`PiSpec.comap_map_eval`).  Taking Jacobson radicals commutes
with `comap` along a surjection (`Ideal.comap_jacobson_of_surjective`), so `𝔭.jacobson = 𝔭` in the
Jacobson factor `R j` transports back verbatim. -/
@[dart_metaproperty]
theorem MP_5_P_125 : MP_5.{u} P_125 := by
  classical
  dsimp [MP_5, P_125, RingProperty.left]
  intro ι _ _ R _ h
  choose hcomm h using h
  let : ∀ i, CommRing (R i) := fun i => @IsMulCommutative.instCommRing (R i) _ (hcomm i)
  refine ⟨PiSpec.isMulCommutative_pi hcomm, ?_⟩
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  have := hP
  obtain ⟨j, hj⟩ := PiSpec.exists_idem_notMem R P
  have hp := PiSpec.map_isPrime hj
  have key : (Ideal.comap (Pi.evalRingHom R j) (P.map (Pi.evalRingHom R j))).jacobson
      = Ideal.comap (Pi.evalRingHom R j) (P.map (Pi.evalRingHom R j)) := by
    rw [← Ideal.comap_jacobson_of_surjective (PiSpec.evalRingHom_surjective j),
      isJacobsonRing_iff_prime_eq.mp (h j) _ hp]
  rwa [PiSpec.comap_map_eval hj] at key

/-- **`MP_11` ("is local") is TRUE for `P_125` (Jacobson).**  DART-unrecorded.  A *local* Jacobson
ring is zero-dimensional (`J(0) = √0` and `J(0)` is the maximal ideal), so if every stalk is
Jacobson then every stalk at a maximal ideal is zero-dimensional, hence so is `R`
(`krullDimLE_zero_of_forall_maximal`), and a zero-dimensional ring is Jacobson. -/
@[dart_metaproperty]
theorem MP_11_P_125 : MP_11 P_125 := by
  dsimp only [MP_11]
  intro R _ _ H
  have h0 : Ring.KrullDimLE 0 R := krullDimLE_zero_of_forall_maximal fun m hm => by
    obtain ⟨_, hJ⟩ := @H m hm.isPrime
    refine krullDimLE_zero_of_isLocalRing_of_jacobson_nil fun x hx => ?_
    have hrad := hJ.out' _ (Ideal.radical_isRadical ⊥)
    have hx' := Ideal.jacobson_mono (bot_le : (⊥ : Ideal _) ≤ Ideal.radical ⊥) hx
    rw [hrad] at hx'
    exact mem_nilradical.mp hx'
  exact ⟨⟨⟨mul_comm⟩⟩, (inferInstance : IsJacobsonRing R)⟩

end DartLean
