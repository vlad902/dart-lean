module

public import DartLean.Slop.RingProperties.P_166.Meta
public import DartLean.Slop.Localization.LocalizationNonLocalEngine
public import DartLean.Slop.Framework.BooleanWitnessFieldFamily
public import Mathlib.MeasureTheory.Covering.Besicovitch

@[expose] public section

namespace DartLean

/-- DaRT: `PROP_000166` (H-local domain) is not stable under finite (`MP_5`) or arbitrary
(`MP_6`) products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite
product of fields: each factor is an H-local domain but the product has zero divisors.
`QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically. -/
@[dart_metaproperty]
theorem not_MP_5_P_166.{u} : ¬ MP_5.{u} P_166 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_166)
    (fun h => by obtain ⟨_, hp⟩ := h; exact hp.1) QWitness.{u} P_166_qWitness

open LocNonLocal in
/-- DaRT-unrecorded: `PROP_000166` does not satisfy `METAPROP_000009` (localization).
`R₃ = k⟦x⟧⟦y⟧⟦z⟧` is a local domain, hence h-local (`T_506`); in `T₃ = R₃[1/(x+y)]` the nonzero
prime `ker(z ↦ 0 : T₃ ↠ k⟦x⟧⟦y⟧[1/(x+y)])` lies in two distinct maximal ideals, pulled back from the
two comaximal ideals `(x/(x+y))`, `(y/(x+y))` of the non-local quotient (`not_P_166_nlWitness3`).
Engine: `DartLean/Slop/Localization/LocalizationNonLocalEngine.lean`. -/
@[dart_metaproperty]
theorem not_MP_9_P_166.{u} : ¬ MP_9.{u} P_166 :=
  fun h => not_P_166_nlWitness3 (h (Submonoid.powers nlS3) (P_166_base NLBase3))

section

universe u

/-- **Arbitrary (not necessarily full) corners — REFUTED.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000166`).

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here the `IsDomain` conjunct,
so the zero
ring fails `P_166` and `MP_7 P_166` is refuted outright by `e = 0` — no ring-theoretic content
is involved.  This says nothing about `MP_8`, which forbids `e = 0`: a full idempotent of a
nontrivial ring is nonzero (`ne_zero_of_full`).

That `e = 0` counts is DART's own convention, not an artifact of this formalization: DART
records `METAPROP_000007` **false** for `PROP_000002` (division ring), `PROP_000054` (field) and
`PROP_000044` (IBN), whose only possible counterexample is exactly this one. -/
@[dart_metaproperty]
theorem not_MP_7_P_166 : ¬ MP_7 P_166 :=
  not_MP_7_of_requires_nontrivial (P := P_166)
    (fun h => haveI := h.2.1; inferInstance) P_166_qWitness

/-- **`ℤ` is an `h`-local domain** in the `P_166` packaging. -/
theorem P_166_intWitness : P_166.left IntWitness.{u} :=
  ⟨inferInstance, inferInstance, isHLocal_hlIntWitness⟩

/-- `ℤ[X]` is not `h`-local: `(X)` is a nonzero prime lying in both `(2, X)` and `(3, X)`. -/
theorem not_isHLocal_polynomial_intWitness :
    ¬ IsHLocal (Polynomial IntWitness.{u}) := by
  set e : IntWitness.{u} ≃+* ℤ := ULift.ringEquiv with he
  set π : Polynomial IntWitness.{u} →+* ℤ :=
    (e : IntWitness.{u} →+* ℤ).comp (Polynomial.evalRingHom (0 : IntWitness.{u})) with hπ
  refine not_isHLocal_of_surjective π (fun r => ⟨Polynomial.C (e.symm r), by simp [hπ]⟩)
    (fun hbot => ?_)
    (PrincipalIdealRing.isMaximal_of_irreducible (Int.prime_two.irreducible))
    (PrincipalIdealRing.isMaximal_of_irreducible (Int.prime_three.irreducible))
    span_two_ne_span_three
  have hX : (Polynomial.X : Polynomial IntWitness.{u}) ∈ RingHom.ker π := by
    simp [hπ, RingHom.mem_ker]
  rw [hbot, Ideal.mem_bot] at hX
  exact Polynomial.X_ne_zero hX

/-- `ℤ⟦X⟧` is not `h`-local: same argument with `constantCoeff` in place of evaluation at `0`. -/
theorem not_isHLocal_powerSeries_intWitness :
    ¬ IsHLocal (PowerSeries IntWitness.{u}) := by
  set e : IntWitness.{u} ≃+* ℤ := ULift.ringEquiv with he
  set π : PowerSeries IntWitness.{u} →+* ℤ :=
    (e : IntWitness.{u} →+* ℤ).comp (PowerSeries.constantCoeff (R := IntWitness.{u})) with hπ
  refine not_isHLocal_of_surjective π (fun r => ⟨PowerSeries.C (e.symm r), by simp [hπ]⟩)
    (fun hbot => ?_)
    (PrincipalIdealRing.isMaximal_of_irreducible (Int.prime_two.irreducible))
    (PrincipalIdealRing.isMaximal_of_irreducible (Int.prime_three.irreducible))
    span_two_ne_span_three
  have hX : (PowerSeries.X : PowerSeries IntWitness.{u}) ∈ RingHom.ker π := by
    simp [hπ, RingHom.mem_ker]
  rw [hbot, Ideal.mem_bot] at hX
  exact PowerSeries.X_ne_zero hX

/-- **`MP_14` (power series rings) — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_14_P_166 : ¬ MP_14.{u} P_166 := by
  intro h14
  dsimp [MP_14] at h14
  obtain ⟨hcomm, hdom, hhl⟩ := h14 (R := IntWitness.{u}) P_166_intWitness
  exact not_isHLocal_powerSeries_intWitness hhl

end

/-- **`MP_11` ("is local") is FALSE for `P_166`.** DaRT-unrecorded. Boolean-witness engine
(`not_MP_11_of_boolean_witness`): every stalk of `BooleanWitness` is a field, and every field has
`P_166` (`P_166_of_isField`), but `∏_ℕ 𝔽₂` is not a domain. -/
@[dart_metaproperty]
theorem not_MP_11_P_166.{u} : ¬ MP_11.{u} P_166 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean (fun hK => P_166_of_isField hK)
    fun ⟨_, hdom, _⟩ => not_isDomain_booleanWitness hdom

end DartLean
