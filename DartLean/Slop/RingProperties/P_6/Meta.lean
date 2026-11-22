module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.Radicals.JacobsonIdempotent
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Radicals.Amitsur
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

namespace DartLean

universe u

/-! # Metaproperties of `P_6` (semiprimitive / Jacobson semisimple)

DART records `PROP_000006` as having exactly the metaproperties Morita invariance (`MP_1`),
matrix-stability (`MP_2`), finite and arbitrary products (`MP_5`/`MP_6`, the latter proved directly
and the former via `MP_5_of_MP_6`), and the full corner `eRe` (`MP_8`). The last of these is proved
here in the stronger form `MP_7` (the corner `eRe` for an *arbitrary* idempotent, full or not),
which DART does not record either way; `MP_8_P_6` is then a free specialization via `MP_8_of_MP_7`.
`MP_2` and `MP_8` are both proved directly (no Morita theory), and `MP_1` is then free from them
via `MP_1_of_MP_2_and_MP_8`. -/

/-- **Matrix rings.** Direct, no Morita theory: Mathlib's `TwoSidedIdeal.matrix_jacobson_bot`
(from `Mathlib/LinearAlgebra/Matrix/Ideal.lean`, the special case `I = ⊥` of
`J(Mₙ(I)) = Mₙ(J(I))`) says `J(Mₙ(R)) = Mₙ(J(R))` as two-sided ideals, so `J(R) = ⊥` gives
`J(Mₙ(R)) = Mₙ(⊥) = ⊥`.  `Ring.jacobson` is the underlying *left* ideal of the two-sided
`TwoSidedIdeal.jacobson ⊥`, matched up by `TwoSidedIdeal.asIdeal_jacobson`/`Ideal.jacobson_bot`. -/
@[dart_metaproperty]
theorem MP_2_P_6 : MP_2 P_6 := by
  dsimp [MP_2, P_6, RingProperty.left]
  intro R _ n hn hR
  have hb : (⊥ : TwoSidedIdeal R).jacobson = ⊥ := by
    ext x
    rw [← TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.asIdeal_jacobson]
    simp only [TwoSidedIdeal.bot_asIdeal, Ideal.jacobson_bot, hR, Ideal.mem_bot]
    simp [← TwoSidedIdeal.mem_asIdeal]
  have key : (⊥ : TwoSidedIdeal (Matrix (Fin n) (Fin n) R)).jacobson = ⊥ := by
    rw [← TwoSidedIdeal.matrix_jacobson_bot, hb, TwoSidedIdeal.matrix_bot]
  have := congrArg TwoSidedIdeal.asIdeal key
  rwa [TwoSidedIdeal.asIdeal_jacobson, TwoSidedIdeal.bot_asIdeal, Ideal.jacobson_bot] at this

/-- **Arbitrary products.** `Ring.jacobson (∀ i, R i) = ⊥` whenever every factor has trivial
Jacobson radical. Proved directly: a maximal *left* ideal `M` of a single factor `R i` pulls back
along the (surjective) evaluation ring hom to a maximal left ideal of the product
(`Ideal.IsMaximal.comap_piEvalRingHom`, valid for an arbitrary — even infinite — index type and
noncommutative factors), so any `x` in the Jacobson radical of the product has `x i ∈ M` for every
maximal ideal `M` of `R i`, i.e. `x i ∈ Ring.jacobson (R i) = ⊥`. -/
@[dart_metaproperty]
theorem MP_6_P_6 : MP_6 P_6 := by
  dsimp [MP_6, P_6, RingProperty.left]
  intro ι _ R _ hR
  rw [Submodule.eq_bot_iff]
  intro x hx
  funext i
  have hxi : x i ∈ Ring.jacobson (R i) := by
    rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]
    intro M hM
    have hMmax : (Ideal.comap (Pi.evalRingHom R i) M).IsMaximal :=
      Ideal.IsMaximal.comap_piEvalRingHom hM
    have hxmem := Ring.jacobson_le_of_isMaximal (Ideal.comap (Pi.evalRingHom R i) M) hx
    simpa [Ideal.mem_comap, Pi.evalRingHom_apply] using hxmem
  rw [hR i] at hxi
  simpa using hxi

@[dart_metaproperty]
theorem MP_5_P_6 : MP_5 P_6 := MP_5_of_MP_6 MP_6_P_6

/-- **The corner `eRe` for an arbitrary idempotent.** If `Ring.jacobson R = ⊥` then
`Ring.jacobson eRe = ⊥`, with *no* fullness hypothesis on `e`: a free specialization of the general
inclusion `J(eRe) ⊆ J(R)` (`JacobsonIdempotent.mem_jacobson_of_corner_mem_jacobson`, see there for
the citation and proof). The degenerate case `e = 0` is not an obstruction: the corner is then the
zero ring, whose only ideal is simultaneously `⊥` and `⊤`.

DART records only `METAPROP_000008` (the full-idempotent case) for `PROP_000006`; this is the
stronger, unconditional statement. -/
@[dart_metaproperty]
theorem MP_7_P_6 : MP_7 P_6 := by
  dsimp [MP_7, P_6, RingProperty.left]
  intro R _ e idem hJ
  rw [Submodule.eq_bot_iff]
  intro q hq
  have hmem := mem_jacobson_of_corner_mem_jacobson idem hq
  rw [hJ, Ideal.mem_bot] at hmem
  exact Subtype.ext hmem

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_6` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_6 : MP_8 P_6 := MP_8_of_MP_7 MP_7_P_6

/-- **Morita invariance.** Free from `MP_2_P_6`/`MP_8_P_6` via `DartLean.Morita`'s generic
`MP_1_of_MP_2_and_MP_8` bridge (Lam's Theorem 18.33: every ring Morita equivalent to `R` is a
full-idempotent corner of a matrix ring over `R`). -/
@[dart_metaproperty]
theorem MP_1_P_6 : MP_1 P_6 := MP_1_of_MP_2_and_MP_8 MP_2_P_6 MP_8_P_6

/-! ### Polynomial rings (`MP_12`) — **TRUE**, via Amitsur's theorem

DART-unrecorded (`METAPROP_000012` has no record for `PROP_000006`);
settled by formalizing Amitsur's theorem in
`DartLean/Slop/Radicals/Amitsur.lean`.

`MP_12 P_6` is true: by **Amitsur's theorem** (Lam, *A First Course in Noncommutative Rings*, 2nd
ed., Theorem 5.10; Amitsur, *Radicals of polynomial rings*, Canad. J. Math. **8** (1956) 355–361)
`J(R[X]) = N[X]` where `N = J(R[X]) ∩ R` is a **nil** ideal of `R`; nil ideals lie in `J(R)`, so
`J(R) = 0` forces `N = 0` and hence `J(R[X]) = 0`.

The hard half is the *gradedness* of `J(R[X])` (G. Bergman's theorem for `ℤ`-graded rings, Lam's
(5.10B)).  The naive substitution `X ↦ X + c` really does fail — it needs `c` central and
torsion-free coefficients for the Vandermonde step — and the fix, due to Bergman and written up by
Passman, is to substitute `X ↦ ζX` over the **cyclotomic extension** `R⟨ζ_p⟩ = R[x]/(1+x+⋯+x^{p-1})`
for two primes `p > deg f`: `ζⁿ f(X) - f(ζX)` has smaller degree, induction gives
`p · aᵢ Xⁱ ∈ J(R⟨ζ_p⟩[X])`, and `R[X]` is a free-central-basis summand of `R⟨ζ_p⟩[X]`, so this
descends to `p · aᵢ Xⁱ ∈ J(R[X])`; Bézout on two primes clears the `p`.  See
`DartLean/Slop/Radicals/Amitsur.lean` for the whole development (`Amitsur.coeff_mem_jacobson`). -/

/-- **Polynomial rings.**  `J(R) = 0 ⟹ J(R[X]) = 0`, by Amitsur's theorem (every coefficient of
an element of `J(R[X])` lies in `J(R)`). -/
@[dart_metaproperty]
theorem MP_12_P_6 : MP_12 P_6 := by
  dsimp [MP_12, P_6, RingProperty.left]
  intro R _ h
  exact Amitsur.jacobson_polynomial_eq_bot h

/-! ### `MP_11` (locality) is **TRUE** for `P_6` -/

/-- **`MP_11` is TRUE for `P_6` (semiprimitive).**  DART-unrecorded.  If every stalk has zero
radical then every `R_𝔪` is a field (`J(R_𝔪) = 𝔪R_𝔪`); an element `x ∈ J(R)` lies in every
maximal `𝔪`, so `x/1 ∈ 𝔪R_𝔪 = 0` at every maximal ideal, whence `x = 0`
(`eq_zero_of_localization_atPrime_maximal`). -/
@[dart_metaproperty]
theorem MP_11_P_6 : MP_11 P_6 := by
  intro R _ _ H
  change Ring.jacobson R = ⊥
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Ideal.mem_bot]
  refine eq_zero_of_localization_atPrime_maximal fun 𝔪 h𝔪 => ?_
  have hJ : Ring.jacobson (Localization.AtPrime 𝔪) = ⊥ := @H 𝔪 h𝔪.isPrime
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at hJ
  have hx𝔪 : x ∈ 𝔪 := Ring.jacobson_le_of_isMaximal 𝔪 hx
  have hmem : algebraMap R (Localization.AtPrime 𝔪) x ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime 𝔪) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hx𝔪
  rw [hJ, Ideal.mem_bot] at hmem
  exact hmem

end DartLean
