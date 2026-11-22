module

public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.Localization.LocalizationAtPrimeTransfer
public import DartLean.Slop.Rings.R_61.Def
public import DartLean.Slop.Excellence.LocalizationExcellent
public import DartLean.Slop.Completion.AlmostMaximalDomain
public import DartLean.Slop.RingProperties.P_174.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Regular.StableRange

@[expose] public section

/-! # `R_61`: ring-property facts

Proofs of `P_m` facts about `R_61` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000061` is **local** (`PROP_000023`, `has_on_left = has_on_right = true`)

DART's recorded reason is
`localizing at a prime ideal results in a local ring`.
The `IsLocalRing R_61` instance is already established in `DartLean/Slop/Rings/R_61/Def.lean`;
`P_23` is a `SymmetricRingProperty`, so this covers both recorded sides. -/

/-- **`PROP_000023` holds for `RING_000061`.** -/
@[dart_ring_property]
theorem P_23_R_61 : P_23 R_61 := inferInstanceAs (IsLocalRing R_61)

end

section

/-! ### `RING_000061` is **stable range 1** (`PROP_000027`, `has_on_left = has_on_right = true`)

DART's recorded reason is
`Logic 197: exchange and quasi-duo on the left or right ===> stable range 1`.
We instead get it straight from `PROP_000023`: `R_61` is local (`P_23_R_61`), and every local
ring has stable range 1 — Bass' observation that `x + y = 1` forces `x` or `y` to be a unit
(`isStableRange1_of_isLocalRing` in `DartLean/Slop/Regular/StableRange.lean`).

`P_27` is a `SymmetricRingProperty`, so this single statement covers both recorded sides. -/

/-- **`PROP_000027` holds for `RING_000061`.** -/
@[dart_ring_property]
theorem P_27_R_61 : P_27 R_61 :=
  haveI : IsLocalRing R_61 := p₂₃_iff_isLocalRing.mp P_23_R_61
  p₂₇_iff_isStableRange1.mpr isStableRange1_of_isLocalRing

end

section

/-- **`R_61 = ℚ[X, Y]_{(X,Y)}` is a regular ring.**

`ℚ[X, Y]` is regular (`MvPolynomial.isRegularRing_of_isRegularRing` over the field `ℚ`), and
regularity is a pointwise-at-primes condition, so it descends to any localization by the prime
correspondence `(S⁻¹R)_q ≃ R_{q ∩ R}` (`forall_isPrime_localizationAtPrime_localization`). -/
instance R_61_isRegularRing : IsRegularRing R_61 := by
  rw [isRegularRing_iff]
  intro q hq
  refine forall_isPrime_localizationAtPrime_localization (R := Q2_61) m_61.primeCompl
    (fun A _ => IsRegularLocalRing A) (fun {A B} _ _ _ e hA => ?_) (fun p _ => inferInstance) q
  have : IsRegularLocalRing A := hA
  have : IsLocalRing B := RingEquiv.isLocalRing e
  exact IsRegularLocalRing.of_ringEquiv e

instance R_61_isRegularLocalRing : IsRegularLocalRing R_61 :=
  IsRegularLocalRing.of_isRegularRing_of_isLocalRing R_61

/-- DART records `RING_000061 × PROP_000116` ("regular") as **has**. -/
@[dart_ring_property]
theorem P_116_R_61 : P_116 R_61 := by
  dsimp [P_116]
  exact ⟨⟨⟨mul_comm⟩⟩, inferInstance⟩

end

section

instance Q2_61_finiteType : Algebra.FiniteType ℚ Q2_61 :=
  inferInstanceAs (Algebra.FiniteType ℚ (MvPolynomial (Fin 2) ℚ))

/-- `ℚ[X, Y]_{(X, Y)}` is excellent: DART's reason is "localization of a finite extension of an
excellent ring (the rationals)".  `ℚ[X, Y]` is a finitely generated algebra over a field, hence
excellent, and each conjunct passes to localizations. -/
@[dart_ring_property]
theorem P_136_R_61 : P_136 R_61 :=
  P_136_of_isLocalization Q2_61
    (isGrothendieckRing_of_finiteType_field Q2_61 Q2_61_finiteType)
    (isJ2_of_finiteType_field Q2_61 Q2_61_finiteType) m_61.primeCompl R_61

end

section

/-! ### `RING_000061` is **not** an almost maximal domain

DaRT records `PROP_000169 = false` for `RING_000061` as a *directly-input* fact, with
`reason_left: "This is a local domain that isn't a valuation ring"`.

**That stated reason is not valid** under `PROP_000169`'s corrected definition — Brandal's
"almost maximal ring + domain" (see `P_169`'s docstring). Brandal makes exactly this point on the page the
definition cites: `k[[X, Y]]` is a local domain that is *not* a valuation ring and yet, being
complete, *is* a maximal — hence almost maximal — ring. So "local domain, not a valuation ring"
never was a reason to fail the property.

**The recorded value is nevertheless correct**, for a different reason: `R_61` is not complete.
Concretely `R_61 ⧸ (X)` is `ℚ[Y]_{(Y)}`, which is countable while its `Y`-adic Cauchy sequences
are not, so it is not linearly compact and `R_61` has a nonzero quotient that is not a maximal
ring.

The proof never builds the isomorphism `R_61 ⧸ (X) ≅ ℚ[Y]_{(Y)}`. All it needs is that
`ȳ ^ (j + 1)` never divides `ȳ ^ j` in `R_61 ⧸ (X)`, and that is read off the ring map
`psi_61 : R_61 → ℚ⟦T⟧` (`X ↦ 0`, `Y ↦ T`) from `Def.lean`: the relation would push forward to
`T ^ j = T ^ (j + 1) * u` in `ℚ⟦T⟧`, i.e. `1 = T * u`, which has no constant term.
`not_isLinearlyCompact_of_countable` then finishes with Cantor.
-/

/-- The nonzero ideal `(X) ⊆ R_61` whose quotient fails to be linearly compact. -/
noncomputable def I_61 : Ideal R_61 := Ideal.span {x_61}

theorem I_61_ne_bot : I_61 ≠ ⊥ :=
  fun h ↦ x_61_ne_zero (Ideal.span_singleton_eq_bot.mp h)

instance : Countable (R_61 ⧸ I_61) :=
  Function.Surjective.countable (f := Ideal.Quotient.mk I_61) Ideal.Quotient.mk_surjective

/-- **No power of `ȳ` is "one step" divisible in `R_61 ⧸ (X)`.**

If `ȳ ^ j = ȳ ^ (j + 1) * b̄` then, lifting `b̄` to `a` and pushing along `psi_61` (which kills `X`
and sends `Y` to `T`), `T ^ j = T ^ (j + 1) * psi_61 a` in `ℚ⟦T⟧`. Cancelling `T ^ j` in that
domain gives `1 = T * psi_61 a`, whose constant term reads `1 = 0`. -/
theorem R_61_pow_y_not_dvd (j : ℕ) :
    ¬ (Ideal.Quotient.mk I_61 y_61) ^ (j + 1) ∣ (Ideal.Quotient.mk I_61 y_61) ^ j := by
  rintro ⟨b, hb⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_pow, ← map_pow, ← map_mul, Ideal.Quotient.eq] at hb
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hb
  -- Push the relation into `ℚ⟦T⟧`, where `X ↦ 0` and `Y ↦ T`.
  have hpsi : (PowerSeries.X : PowerSeries ℚ) ^ j = PowerSeries.X ^ (j + 1) * psi_61 a := by
    have h := congrArg psi_61 hc
    simp only [map_sub, map_mul, map_pow, psi_61_x, psi_61_y, zero_mul] at h
    exact sub_eq_zero.mp h
  -- Cancel `T ^ j`.
  have hX : (PowerSeries.X : PowerSeries ℚ) ≠ 0 := PowerSeries.X_ne_zero
  have hstep : (PowerSeries.X : PowerSeries ℚ) ^ j * 1
      = PowerSeries.X ^ j * (PowerSeries.X * psi_61 a) :=
    calc (PowerSeries.X : PowerSeries ℚ) ^ j * 1 = PowerSeries.X ^ j := mul_one _
      _ = PowerSeries.X ^ (j + 1) * psi_61 a := hpsi
      _ = PowerSeries.X ^ j * (PowerSeries.X * psi_61 a) := by ring
  have hone : (1 : PowerSeries ℚ) = PowerSeries.X * psi_61 a :=
    mul_left_cancel₀ (pow_ne_zero j hX) hstep
  -- Read off constant terms: `1 = 0` in `ℚ`.
  have := congrArg PowerSeries.constantCoeff hone
  simp at this

/-- `R_61` is not an almost maximal ring (`PROP_000174`): its quotient by the nonzero ideal `(X)`
is countable but would have to absorb a `Set ℕ`'s worth of `ȳ`-adic limits. -/
@[dart_ring_property]
theorem not_P_174_R_61 : ¬ P_174 R_61 := by
  rintro ⟨hcomm, hq⟩
  exact not_isLinearlyCompact_of_countable R_61_pow_y_not_dvd
    ((p170_left_iff_isLinearlyCompact _).mp (hq I_61 I_61_ne_bot).2)

end

end DartLean
