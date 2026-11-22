module

public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.RingProperties.P_130.Def
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Divisibility.FieldDomainProperties
public import DartLean.Slop.Matrix.CornerZero
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-- `QWitness = ULift ℚ`, a field, is (vacuously) a Krull domain: its only prime ideal is `⊥`
(`Ideal.eq_bot_or_top`), whose height is `0` (`Ideal.height_bot`), so no ideal has height `1`
and the first and third clauses of `IsKrullDomainPred` hold vacuously. The second clause's
hypothesis is then vacuously true for every `x : FractionRing QWitness`, so it demands
`algebraMap QWitness (FractionRing QWitness)` be surjective outright, which it is since
`QWitness` is a field: the canonical algebra equivalence `FractionRing QWitness ≃ₐ[QWitness]
QWitness` (`IsLocalization.algEquiv`, using that a field is its own fraction ring,
`IsFractionRing.instSelf`) is in particular surjective. -/
theorem P_130_qWitness.{u} : P_130 QWitness.{u} := by
  refine ⟨inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro P hP hht
    have hPp : P.IsPrime := hP
    rcases Ideal.eq_bot_or_top P with rfl | rfl
    · simp at hht
    · exact absurd rfl hPp.ne_top
  · intro x _
    let e : FractionRing QWitness.{u} ≃ₐ[QWitness.{u}] QWitness.{u} :=
      IsLocalization.algEquiv (nonZeroDivisors QWitness.{u}) (FractionRing QWitness.{u})
        QWitness.{u}
    refine ⟨e x, e.injective ?_⟩
    simp [e.commutes]
  · intro r _
    have hempty : {P : Ideal QWitness.{u} | P.IsPrime ∧ P.height = 1 ∧ r ∈ P} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro P ⟨hPp, hPh, -⟩
      have : P.IsPrime := hPp
      rcases Ideal.eq_bot_or_top P with rfl | rfl
      · simp at hPh
      · exact absurd rfl hPp.ne_top
    rw [hempty]
    exact Set.finite_empty

/-- DaRT: `PROP_000130` (Krull domain) is not stable under finite (`MP_5`) or arbitrary
(`MP_6`) products, witnessed by `RING_000009 = ℤ/(n)` (`n` squarefree, not prime) `≅` a finite
product of fields: each factor is a Krull domain (vacuously) but the product has zero
divisors, so is not even a domain. `QWitness × QWitness` (`ℚ × ℚ`) is the same argument,
universe-polymorphically. -/
@[dart_metaproperty]
theorem not_MP_5_P_130.{u} : ¬ MP_5.{u} P_130 :=
  PiDomainObstruction.not_MP_5_of_isDomain (P := P_130)
    (fun h => by obtain ⟨_, hdom, _⟩ := h; exact hdom) QWitness.{u} P_130_qWitness

/-- **Arbitrary corners — REFUTED.**  `e = 0` is a legal idempotent and `0·R·0` is the zero ring,
which is not a domain, hence not a Krull domain; `ULift ℚ` is (`P_130_qWitness`). -/
@[dart_metaproperty]
theorem not_MP_7_P_130.{u} : ¬ MP_7.{u} P_130 :=
  not_MP_7_of_requires_nontrivial (fun h => by obtain ⟨_, _, _⟩ := h; infer_instance)
    P_130_qWitness.{u}

/-- `P_130` (Krull domain) forces the ring to be a domain. -/
theorem isDomain_of_P_130 {R : Type*} [Ring R] (h : P_130.left R) : IsDomain R := by
  obtain ⟨_, hd, _⟩ := h
  exact hd

/-- **`MP_11` ("is local") is FALSE for `P_130` (Krull domain).**  DART-unrecorded.  Every stalk of the
Boolean ring `∏_ℕ 𝔽₂` (`BooleanWitness`) is a field, which has `P_130` (`P_130_of_field`), but
`∏_ℕ 𝔽₂` is not a domain (`not_MP_11_of_forces_isDomain`). -/
@[dart_metaproperty]
theorem not_MP_11_P_130.{u} : ¬ MP_11.{u} P_130 :=
  not_MP_11_of_forces_isDomain (fun h => isDomain_of_P_130 h) P_130_of_field

end DartLean
