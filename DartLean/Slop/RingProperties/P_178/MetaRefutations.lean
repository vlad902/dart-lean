module

public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_63.LocalizationAway2
public import DartLean.Slop.Rings.R_100015.Def
public import DartLean.Slop.Framework.BooleanWitnessFieldFamily
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Hand-written refutations for `P_178` -/

namespace DartLean

/-- `PROP_000178` (subdirectly irreducible) does not pass to localizations (`METAPROP_000009`). Witness:
`R_63 = ℤ ⋉ ℤ(2^∞)` has `P_178` (its minimum nonzero ideal `0 ⋉ ⟨e 1⟩`), while
`R_63[1/(2,0)] ≅ ℤ[1/2]` (`LocR63.localizationOf`) is a domain but not a field. -/
@[dart_metaproperty]
theorem not_MP_9_P_178.{u} : ¬ MP_9.{u} P_178 :=
  LocR63.localizationOf.not_MP_9 (P_178.ulift_iff.mpr P_178_R_63)
    (fun h => LocR63.not_P_178_Z2 (P_178.ulift_iff.mp h))

/-- `PROP_000178` is not inherited by centres (`METAPROP_000010`): `𝔽₂[Q₈] = R_25` has it,
but its centre (local, `𝔪² = 0`, with the two independent minimal ideals spanned by the class
sums `a + a³` and `x + xa²`) does not.  See `DartLean/Slop/Rings/R_100015/Def.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_178.{u} : ¬ MP_10.{u} P_178 :=
  R_100015.not_MP_10_of_R_25 (P_178.ulift_iff.mpr P_178_R_25)
    (fun h => R_100015.not_P_178_C (P_178.ulift_iff.mp h))

section

universe u

theorem P_178_qWitness : P_178 QWitness.{u} := by
  refine ⟨⊤, top_ne_bot, fun J hJ => ?_⟩
  rw [(IsSimpleOrder.eq_bot_or_eq_top J).resolve_left hJ]

/-! ### Finite and arbitrary products (`MP_5`/`MP_6`) are **FALSE** for `P_178` -/

/-- **Finite products — REFUTED.**  DART-unrecorded (`METAPROP_000005` has no
record for `PROP_000178`).

A product of two nontrivial rings has *no* monolith: the coordinate idempotent `e = (1, 0)` cuts
out two nonzero two-sided ideals `Re` and `R(1 - e)` whose intersection is `0` (an `x` in both
satisfies `e * x = x` and `x - e * x = x`, so `e * x = 0` and `x = 0`), and a minimum nonzero
ideal would have to sit inside both (`not_exists_monolith_of_central_idempotent`,
`DartLean/Slop/Products/PiCentralIdempotent.lean`).  Witness: `PiPairWitness = ℚ × ℚ`, each factor a field
whose monolith is `⊤`.

This is the ideal-theoretic shadow of the same fact: a subdirectly irreducible ring cannot be a
nontrivial subdirect *product* in a way that splits, so `MP_5` fails for structural reasons. -/
@[dart_metaproperty]
theorem not_MP_5_P_178 : ¬ MP_5.{u} P_178 :=
  not_MP_5_of_qWitness_pair P_178_qWitness not_exists_monolith_piPairWitness

end

/-! ## `MP_12` (polynomial rings) and `MP_14` (power series) — **REFUTED**

DART-unrecorded.  For **every** nontrivial `R`, neither `R[X]` nor `R⟦X⟧` is subdirectly
irreducible: the two-sided ideals `Jₙ = {g | gᵢ = 0 for i < n}` are all nonzero (`Xⁿ ∈ Jₙ`) and
any `f ≠ 0` with `f_d ≠ 0` escapes `J_{d+1}`, so no nonzero ideal lies below all of them.
Witness: `ℚ` (`P_178_R_2`), with `RR_167` (`R_7 = ℚ[X]`) and `RR_166` (`R_184 = ℚ⟦X⟧`). -/

namespace SubdirectlyIrreducibleChain

/-- A ring with a family of nonzero two-sided ideals with zero intersection is not subdirectly
irreducible. -/
theorem not_P_178 {A : Type*} [Ring A] (J : ℕ → TwoSidedIdeal A) (hJ : ∀ n, J n ≠ ⊥)
    (hsep : ∀ f : A, f ≠ 0 → ∃ n, f ∉ J n) : ¬ P_178 A := by
  rintro ⟨I, hI, hmin⟩
  obtain ⟨f, hfI, hf0⟩ : ∃ f ∈ I, f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI (eq_bot_iff.mpr fun f hf => (TwoSidedIdeal.mem_bot _).mpr (hcon f hf))
  obtain ⟨n, hn⟩ := hsep f hf0
  exact hn (hmin (J n) (hJ n) hfI)

theorem not_P_178_polynomial (R : Type*) [Ring R] [Nontrivial R] : ¬ P_178 (Polynomial R) := by
  let J : ℕ → TwoSidedIdeal (Polynomial R) := fun n => TwoSidedIdeal.mk'
    {g | ∀ i < n, g.coeff i = 0} (fun i _ => by simp)
    (fun hx hy i hi => by simp [hx i hi, hy i hi]) (fun hx i hi => by simp [hx i hi])
    (fun {x y} hy i hi => by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [hy p.2 (by have := Finset.mem_antidiagonal.mp hp; omega), mul_zero])
    (fun {x y} hx i hi => by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [hx p.1 (by have := Finset.mem_antidiagonal.mp hp; omega), zero_mul])
  refine not_P_178 J (fun n h0 => ?_) (fun f hf => ?_)
  · have hmem : (Polynomial.X ^ n : Polynomial R) ∈ J n :=
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun i hi => by
        simp [Polynomial.coeff_X_pow, Nat.ne_of_lt hi]
    rw [h0, TwoSidedIdeal.mem_bot] at hmem
    simpa using congrArg (·.coeff n) hmem
  · obtain ⟨d, hd⟩ : ∃ d, f.coeff d ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hf (AddMonoidAlgebra.ext <| Finsupp.ext fun i => by simp [hcon i])
    exact ⟨d + 1, fun h => hd (((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp h) d d.lt_succ_self)⟩

theorem not_P_178_powerSeries (R : Type*) [Ring R] [Nontrivial R] :
    ¬ P_178 (PowerSeries R) := by
  let J : ℕ → TwoSidedIdeal (PowerSeries R) := fun n => TwoSidedIdeal.mk'
    {g | ∀ i < n, PowerSeries.coeff i g = 0} (fun i _ => by simp)
    (fun hx hy i hi => by simp [hx i hi, hy i hi]) (fun hx i hi => by simp [hx i hi])
    (fun {x y} hy i hi => by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [hy p.2 (by have := Finset.mem_antidiagonal.mp hp; omega), mul_zero])
    (fun {x y} hx i hi => by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [hx p.1 (by have := Finset.mem_antidiagonal.mp hp; omega), zero_mul])
  refine not_P_178 J (fun n h0 => ?_) (fun f hf => ?_)
  · have hmem : (PowerSeries.X ^ n : PowerSeries R) ∈ J n :=
      (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mpr fun i hi => by
        simp [PowerSeries.coeff_X_pow, Nat.ne_of_lt hi]
    rw [h0, TwoSidedIdeal.mem_bot] at hmem
    simpa using congrArg (PowerSeries.coeff n) hmem
  · obtain ⟨d, hd⟩ : ∃ d, PowerSeries.coeff d f ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hf (PowerSeries.ext fun i => by simp [hcon i])
    exact ⟨d + 1, fun h => hd (((TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).mp h) d d.lt_succ_self)⟩

end SubdirectlyIrreducibleChain

/-- **`MP_11` ("is local") is FALSE for `P_178`.** DaRT-unrecorded. Boolean-witness engine
(`not_MP_11_of_boolean_witness`): every stalk of `BooleanWitness` is a field, and every field has
`P_178` (`P_178_of_isField`), but `∏_ℕ 𝔽₂` is not subdirectly irreducible: `(e₀)` and `(1 - e₀)` are
nonzero and meet in `0`. -/
@[dart_metaproperty]
theorem not_MP_11_P_178.{u} : ¬ MP_11.{u} P_178 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean (fun hK => P_178_of_isField hK)
    not_P_178_booleanWitness

end DartLean
