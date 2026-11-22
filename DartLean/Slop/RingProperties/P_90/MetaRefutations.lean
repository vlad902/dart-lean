module

public import DartLean.Slop.Rings.R_100192.Def
public import DartLean.Slop.Rings.R_100222.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingProperties.P_90.Def
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

/-! # Metaproperty refutations for `P_90`

Hand-written `not_MP_<k>_P_90` refutations (moved out of `Meta.lean`). -/

namespace DartLean

/-! ### `MP_11` (locality) is **FALSE** for `P_90` -/

/-- **DCC on left annihilators is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000090`).

Dual to `not_MP_11_P_89`, same engine: the stalks are the finite ring `𝔽₂`, where every
antitone chain of subsets repeats by pigeonhole; while `BooleanWitness` has the strictly
decreasing chain of annihilators `Ann {e_i : i < n}` (`booleanWitnessAnn`), with `e_n` in the
`n`-th but not the `(n+1)`-st.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_90 : ¬ MP_11 P_90 := by
  refine not_MP_11_of_boolean_witness_finite BooleanWitness.boolean ?_ ?_
  · intro K _ _ hfin f _ hanti
    have hanti' : Antitone f := antitone_nat_of_succ_le hanti
    obtain ⟨m, n, hmn, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · refine ⟨m, ?_⟩
      have h := hanti' (Nat.succ_le_of_lt hlt)
      rw [hf]
      exact h
    · refine ⟨n, ?_⟩
      have h := hanti' (Nat.succ_le_of_lt hlt)
      rw [← hf]
      exact h
  · intro h
    obtain ⟨n, hn⟩ := h (fun n => booleanWitnessAnn {i | i < n})
      (fun n => ⟨booleanWitnessIdem '' {i | i < n}, rfl⟩)
      (fun n => booleanWitnessAnn_mono (fun i hi => lt_trans hi (Nat.lt_succ_self n)))
    exact booleanWitnessIdem_notMem_ann (s := {i | i < n + 1}) (Nat.lt_succ_self n)
      (hn (booleanWitnessIdem_mem_ann (s := {i | i < n}) (by simp)))

/-- Every finite ring has DCC on annihilators: `Set R` is finite, so an antitone chain of subsets
repeats. -/
theorem P_90_of_finite {R : Type u} [Ring R] [Finite R] : P_90.left R := by
  intro f _ hanti
  have hanti' : Antitone f := antitone_nat_of_succ_le hanti
  obtain ⟨m, n, hmn, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · exact ⟨m, by have h := hanti' (Nat.succ_le_of_lt hlt); rw [hf]; exact h⟩
  · exact ⟨n, by have h := hanti' (Nat.succ_le_of_lt hlt); rw [← hf]; exact h⟩

/-- **`∏_{n ∈ ℕ} 𝔽₂` fails DCC on annihilators**: `Ann {e_i : i < n}` strictly decreases in `n`. -/
theorem not_P_90_booleanWitness : ¬ P_90.left BooleanWitness.{u} := by
  intro h
  obtain ⟨n, hn⟩ := h (fun n => booleanWitnessAnn.{u} {i | i < n})
    (fun n => ⟨booleanWitnessIdem.{u} '' {i | i < n}, rfl⟩)
    (fun n => booleanWitnessAnn_mono (fun i hi => lt_trans hi (Nat.lt_succ_self n)))
  exact booleanWitnessIdem_notMem_ann (s := {i | i < n + 1}) (Nat.lt_succ_self n)
    (hn (booleanWitnessIdem_mem_ann (s := {i | i < n}) (by simp)))

/-- **Arbitrary products — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_6_P_90 : ¬ MP_6.{u} P_90 :=
  not_MP_6_of_booleanWitness (P_90_of_finite (R := F2Witness.{u})) not_P_90_booleanWitness

/-- `PROP_000090` (DCC on annihilators) does not pass to adic completions (`METAPROP_000013`).
Witness (`DartLean/Slop/Rings/R_100192/Def.lean`): `R = ℤ[X_n : n ∈ ℕ]` is a UFD domain, so it
has `P_90`; along `I = ker(f ↦ (f(δ_m))_m : R → ℤ^ℕ)` the variables are orthogonal idempotents
modulo `I`, which lift to infinitely many nonzero orthogonal idempotents of `R̂_I`, and those kill
`P_90`. -/
@[dart_metaproperty]
theorem not_MP_13_P_90.{u} : ¬ MP_13.{u} P_90 := fun h => by
  obtain ⟨g, hg, h0⟩ := R_100192.exists_orthogonal.{u}
  exact R_100192.not_P_90 hg h0 (h _ R_100192.ker_evalDelta_ne_top R_100192.P_90_left_mvPolynomial)

/-! ### `MP_12` / `MP_14` (polynomial / power series rings) are **FALSE** for `P_90` -/

/-- **DCC on left annihilators does not pass to polynomial rings.**  Witness: the cube-zero
commutative `𝔽₂`-algebra `R_100222.R` (`DartLean/Slop/Rings/R_100222/Def.lean`),
which has only finitely many annihilators, while in `R[X]` the elements `φ_m = s_m + t_m X`,
`ψ_n = v_{n,0} + v_{n,1} X + v_{n,2} X²` satisfy `ψ_n φ_m = 0 ⇔ m ≠ n`.  This replaces the
docstring-only record via Kerr, J. Algebra **134** (1990) 344–352, with a much smaller witness
(which, unlike Kerr's, is not Goldie). -/
@[dart_metaproperty]
theorem not_MP_12_P_90.{u} : ¬ MP_12.{u} P_90 :=
  PolynomialRingOf.not_MP_12 (A := Polynomial R_100222.R) (B := R_100222.R)
    ⟨RingEquiv.refl _⟩ (P_90.ulift_iff.mpr R_100222.P_90_R)
    (fun h => R_100222.not_P_90_polynomial (P_90.ulift_iff.mp h))

end DartLean
