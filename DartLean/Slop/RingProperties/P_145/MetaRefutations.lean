module

public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.RingProperties.P_145.Def
public import DartLean.Slop.CommutativeAlgebra.GoldmanNotDimTwo
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.RingProperties.P_145.IntAdicWitness
public import DartLean.Slop.Divisibility.FieldDomainProperties
public import DartLean.Slop.Rings.R_55.Properties
public import DartLean.Slop.Matrix.CornerZero
public import Mathlib.Data.EReal.Inv
public import Mathlib.RingTheory.PowerSeries.Ideal
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic
public import TauCeti.RingTheory.Nagata

@[expose] public section

namespace DartLean

/-- `QWitness = ULift ℚ`, a field, is a Goldman domain via `u := 1`: `Submonoid.powers 1` is
the trivial submonoid `{1}`, so `IsLocalization.Away 1 (FractionRing QWitness)` reduces to
`algebraMap QWitness (FractionRing QWitness)` being bijective, which it is since `QWitness` is a
field (`IsLocalization.algEquiv`, using that a field is its own fraction ring). -/
theorem P_145_qWitness.{u} : P_145 QWitness.{u} := by
  refine ⟨inferInstance, inferInstance, (1 : QWitness.{u}), one_ne_zero, ?_⟩
  have hbij : Function.Bijective (algebraMap QWitness.{u} (FractionRing QWitness.{u})) := by
    let e : FractionRing QWitness.{u} ≃ₐ[QWitness.{u}] QWitness.{u} :=
      IsLocalization.algEquiv (nonZeroDivisors QWitness.{u}) (FractionRing QWitness.{u})
        QWitness.{u}
    refine ⟨IsFractionRing.injective _ _, fun x => ⟨e x, e.injective ?_⟩⟩
    simp [e.commutes]
  refine IsLocalization.of_le_isUnit_of_bijective
    (M := Submonoid.powers (1 : QWitness.{u})) (fun x hx => ?_) hbij
  obtain ⟨m, hm, rfl⟩ := hx
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp hm
  simp [← hk]

/-- DaRT: `PROP_000145` (Goldman domain) is not stable under finite (`MP_5`) or arbitrary
(`MP_6`) products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite
product of fields: each factor is a Goldman domain but the product has zero divisors, so is not
even a domain. `QWitness × QWitness` (`ℚ × ℚ`) is the same argument, universe-polymorphically. -/
@[dart_metaproperty]
theorem not_MP_5_P_145.{u} : ¬ MP_5.{u} P_145 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_145)
    (fun h => by obtain ⟨_, hdom, _⟩ := h; exact hdom) QWitness.{u} P_145_qWitness

/-- **Arbitrary corners — REFUTED.**  `e = 0` is a legal idempotent and `0·R·0` is the zero ring,
which is not a domain, hence not a Goldman domain; `ULift ℚ` is (`P_145_qWitness`). -/
@[dart_metaproperty]
theorem not_MP_7_P_145.{u} : ¬ MP_7.{u} P_145 :=
  not_MP_7_of_requires_nontrivial (fun h => by obtain ⟨_, _, _⟩ := h; infer_instance)
    P_145_qWitness.{u}

/-- **Power series rings — REFUTED.**  DART-unrecorded.  `ℚ⟦t⟧` is a DVR, hence a Goldman domain
(`P_145_of_isDiscreteValuationRing`), but `ℚ⟦t⟧⟦X⟧` is a Noetherian domain with the chain of primes
`⊥ < ker(constantCoeff) < ker(constantCoeff ∘ constantCoeff)` (i.e. `⊥ < (X) < (t, X)`), so it is
not a Goldman domain (`not_P_145_of_lt_of_lt`, Kaplansky, *Commutative Rings*, §1-3, Thm. 22). -/
@[dart_metaproperty]
theorem not_MP_14_P_145.{u} : ¬ MP_14.{u} P_145 := by
  intro h
  let B := PowerSeries QWitness.{u}
  have hB : P_145.left B := P_145_of_isDiscreteValuationRing
  have hA := h hB
  let f : PowerSeries B →+* B := PowerSeries.constantCoeff
  let g : PowerSeries B →+* QWitness.{u} := (PowerSeries.constantCoeff).comp f
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have : (RingHom.ker g).IsPrime := RingHom.ker_isPrime g
  refine not_P_145_of_lt_of_lt (R := PowerSeries B) (p := RingHom.ker f) (q := RingHom.ker g)
    ?_ ?_ hA
  · intro h0
    have hX : (PowerSeries.X : PowerSeries B) ∈ RingHom.ker f := by
      simp [f]
    rw [h0, Ideal.mem_bot] at hX
    exact PowerSeries.X_ne_zero hX
  · refine lt_of_le_of_ne (fun x hx => ?_) (fun heq => ?_)
    · simp only [RingHom.mem_ker, g, RingHom.comp_apply] at hx ⊢
      rw [hx, map_zero]
    · have ht : (PowerSeries.C (PowerSeries.X : B) : PowerSeries B) ∈ RingHom.ker g := by
        simp [g, f]
      rw [← heq] at ht
      simp only [RingHom.mem_ker, PowerSeries.constantCoeff_C, f] at ht
      exact PowerSeries.X_ne_zero ht

/-- `P_145` (Goldman domain) forces the ring to be a domain. -/
theorem isDomain_of_P_145 {R : Type*} [Ring R] (h : P_145.left R) : IsDomain R := by
  obtain ⟨_, hd, _⟩ := h
  exact hd

/-- **`MP_11` ("is local") is FALSE for `P_145` (Goldman domain).**  DART-unrecorded.  Every stalk of the
Boolean ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is a field, which has `P_145` (`P_145_of_field`), but
`∏_ℕ 𝔽₂` is not a domain (`not_MP_11_of_forces_isDomain`). -/
@[dart_metaproperty]
theorem not_MP_11_P_145.{u} : ¬ MP_11.{u} P_145 :=
  not_MP_11_of_forces_isDomain (fun h => isDomain_of_P_145 h) P_145_of_field

/-- **`MP_13` (adic completion) is FALSE for `P_145` (Goldman domain).**  DART-unrecorded.  Witness: the
semilocal PID `R_55 = ℤ_{(2),(3)}` (a Goldman domain, `P_145_R_55`) completed at `(6)`, which is
`ℤ₂ × ℤ₃`: the idempotent `3` of `R_55 ⧸ 6 ≅ 𝔽₂ × 𝔽₃` lifts to the completion
(`exists_idempotent_adicCompletion_of_mod`), so the completion is not a domain. -/
@[dart_metaproperty]
theorem not_MP_13_P_145.{u} : ¬ MP_13.{u} P_145 :=
  not_MP_13_of_forces_isDomain_R_55 (fun h => isDomain_of_P_145 h) (P_145.ulift_iff.mpr P_145_R_55)

end DartLean
