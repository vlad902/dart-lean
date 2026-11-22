module

public import DartLean.Slop.Rings.R_100192.Def
public import DartLean.Slop.Rings.R_100222.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.RingProperties.P_89.Def
public import DartLean.Slop.Products.PiBooleanProducts
public import DartLean.Slop.Framework.LocalMetaProperty

@[expose] public section

/-! # Metaproperty refutations for `P_89`

Hand-written `not_MP_<k>_P_89` refutations (moved out of `Meta.lean`). -/

namespace DartLean

/-! ### `MP_11` (locality) is **FALSE** for `P_89` -/

/-- **ACC on left annihilators is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000089`).

Via the *finite-stalk* engine: every stalk of `BooleanWitness` is `𝔽₂`
(`finite_localizationAtPrime_of_boolean`), and in a **finite** ring `Set K` is finite, so any
monotone `ℕ`-indexed chain of subsets must repeat (pigeonhole) and hence stabilises — the
annihilator hypothesis is not even needed.

But `BooleanWitness` has the strictly increasing chain of annihilators
`Ann {e_i : i ≥ n} = {a | a_i = 0 for all i ≥ n}` (`booleanWitnessAnn`), with
`e_n` in the `(n+1)`-st but not the `n`-th.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/
@[dart_metaproperty]
theorem not_MP_11_P_89 : ¬ MP_11 P_89 := by
  refine not_MP_11_of_boolean_witness_finite BooleanWitness.boolean ?_ ?_
  · intro K _ _ hfin f _ hmono
    have hmono' : Monotone f := monotone_nat_of_le_succ hmono
    obtain ⟨m, n, hmn, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · refine ⟨m, ?_⟩
      have h := hmono' (Nat.succ_le_of_lt hlt)
      rw [← hf] at h
      exact h
    · refine ⟨n, ?_⟩
      have h := hmono' (Nat.succ_le_of_lt hlt)
      rw [hf] at h
      exact h
  · intro h
    obtain ⟨n, hn⟩ := h (fun n => booleanWitnessAnn {i | n ≤ i})
      (fun n => ⟨booleanWitnessIdem '' {i | n ≤ i}, rfl⟩)
      (fun n => booleanWitnessAnn_mono (fun i hi => le_trans (Nat.le_succ n) hi))
    exact booleanWitnessIdem_notMem_ann (s := {i | n ≤ i}) (n := n) (by simp)
      (hn (booleanWitnessIdem_mem_ann (s := {i | n + 1 ≤ i}) (by simp)))

/-- Every finite ring has ACC on annihilators: `Set R` is finite, so a monotone chain of subsets
repeats.  (The annihilator hypothesis is not needed.) -/
theorem P_89_of_finite {R : Type u} [Ring R] [Finite R] : P_89.left R := by
  intro f _ hmono
  have hmono' : Monotone f := monotone_nat_of_le_succ hmono
  obtain ⟨m, n, hmn, hf⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hmn with hlt | hlt
  · exact ⟨m, by have h := hmono' (Nat.succ_le_of_lt hlt); rw [← hf] at h; exact h⟩
  · exact ⟨n, by have h := hmono' (Nat.succ_le_of_lt hlt); rw [hf] at h; exact h⟩

/-- **`∏_{n ∈ ℕ} 𝔽₂` fails ACC on annihilators**: `Ann {e_i : i ≥ n}` strictly increases in `n`. -/
theorem not_P_89_booleanWitness : ¬ P_89.left BooleanWitness.{u} := by
  intro h
  obtain ⟨n, hn⟩ := h (fun n => booleanWitnessAnn.{u} {i | n ≤ i})
    (fun n => ⟨booleanWitnessIdem.{u} '' {i | n ≤ i}, rfl⟩)
    (fun n => booleanWitnessAnn_mono (fun i hi => le_trans (Nat.le_succ n) hi))
  exact booleanWitnessIdem_notMem_ann (s := {i | n ≤ i}) (n := n) (by simp)
    (hn (booleanWitnessIdem_mem_ann (s := {i | n + 1 ≤ i}) (by simp)))

/-- **Arbitrary products — REFUTED.** -/
@[dart_metaproperty]
theorem not_MP_6_P_89 : ¬ MP_6.{u} P_89 :=
  not_MP_6_of_booleanWitness (P_89_of_finite (R := F2Witness.{u})) not_P_89_booleanWitness

/-- `PROP_000089` (ACC on annihilators) does not pass to adic completions (`METAPROP_000013`).
Witness (`DartLean/Slop/Rings/R_100192/Def.lean`): `R = ℤ[X_n : n ∈ ℕ]` is a UFD domain, so it
has `P_89`; along `I = ker(f ↦ (f(δ_m))_m : R → ℤ^ℕ)` the variables are orthogonal idempotents
modulo `I`, which lift to infinitely many nonzero orthogonal idempotents of `R̂_I`, and those kill
`P_89`. -/
@[dart_metaproperty]
theorem not_MP_13_P_89.{u} : ¬ MP_13.{u} P_89 := fun h => by
  obtain ⟨g, hg, h0⟩ := R_100192.exists_orthogonal.{u}
  exact R_100192.not_P_89 hg h0 (h _ R_100192.ker_evalDelta_ne_top R_100192.P_89_left_mvPolynomial)

/-! ### `MP_12` / `MP_14` (polynomial / power series rings) are **FALSE** for `P_89` -/

/-- **ACC on left annihilators does not pass to polynomial rings.**  Witness: the cube-zero
commutative `𝔽₂`-algebra `R_100222.R` (`DartLean/Slop/Rings/R_100222/Def.lean`),
which has only finitely many annihilators, while in `R[X]` the elements `φ_m = s_m + t_m X`,
`ψ_n = v_{n,0} + v_{n,1} X + v_{n,2} X²` satisfy `ψ_n φ_m = 0 ⇔ m ≠ n`.  This replaces the
docstring-only record via Kerr, J. Algebra **134** (1990) 344–352, with a much smaller witness
(which, unlike Kerr's, is not Goldie). -/
@[dart_metaproperty]
theorem not_MP_12_P_89.{u} : ¬ MP_12.{u} P_89 :=
  PolynomialRingOf.not_MP_12 (A := Polynomial R_100222.R) (B := R_100222.R)
    ⟨RingEquiv.refl _⟩ (P_89.ulift_iff.mpr R_100222.P_89_R)
    (fun h => R_100222.not_P_89_polynomial (P_89.ulift_iff.mp h))

end DartLean
