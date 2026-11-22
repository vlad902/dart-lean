module

public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.Framework.RingRelationMeta
public import DartLean.Slop.Rings.R_63.LocalizationAway2
public import DartLean.Slop.Rings.R_122.Properties
public import DartLean.Slop.Triangular.TriangularCorner
public import DartLean.Slop.PI.JensenJondrupCenter
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Rings.R_122.Completion
public import DartLean.Slop.Rings.R_1.P_101
public import DartLean.Slop.Rings.R_19.P_generated

@[expose] public section

/-! # Hand-written relation-witnessed refutations for `P_103` -/

namespace DartLean

/-- `PROP_000103` (finitely cogenerated) does not pass to localizations (`METAPROP_000009`). Witness:
`R_63 = ℤ ⋉ ℤ(2^∞)` has `P_103` (its minimum nonzero ideal `0 ⋉ ⟨e 1⟩`), while
`R_63[1/(2,0)] ≅ ℤ[1/2]` (`LocR63.localizationOf`) is a domain but not a field. -/
@[dart_metaproperty]
theorem not_MP_9_P_103.{u} : ¬ MP_9.{u} P_103 :=
  LocR63.localizationOf.not_MP_9 (P_103.ulift_iff.mpr LocR63.P_103_R_63T)
    (fun h => LocR63.not_P_103_Z2 (P_103.ulift_iff.mp h))

/-- `PROP_000103` (finitely cogenerated) is **not** inherited by centres (`METAPROP_000010`):
Jensen–Jøndrup-type witness `R = {[[a, b, c], [0, s a, 0], [0, 0, a]]} ⊆ M₃(ℚ(t₀, t₁, …))`
(`s : tᵢ ↦ tᵢ₊₁`) is left Artinian, hence has `P_103`, while its centre `{a + c v : s a = a}`
does not: `Z(R)` has infinite uniform dimension (`not_P_85_Z`, via `T_278`).
See `DartLean/Slop/PI/JensenJondrupCenter.lean`. -/
@[dart_metaproperty]
theorem not_MP_10_P_103.{u} : ¬ MP_10.{u} P_103 :=
  JensenJondrupCenter.not_MP_10_of JensenJondrupCenter.P_103_left_R
    JensenJondrupCenter.not_P_103_Z

section

universe u

/-! **Being finitely cogenerated is not a local property.**  DART-unrecorded (`METAPROP_000011` has no record for `PROP_000103`).

The Boolean-ring engine (`DartLean/Slop/Framework/LocalMetaProperty.lean`): every stalk of a Boolean ring is
a field (`isField_localizationAtPrime_of_boolean`), so `MP_11` would force `BooleanWitness = ∏_{n ∈ ℕ} 𝔽₂` to have the property.  A field is finitely cogenerated: if
`⨅ N i = ⊥` then some `N i = ⊥` (otherwise all are `⊤`), and `{i}` works.  But in
`BooleanWitness` the coordinate annihilators `N_i = {a | a_i = 0}` (`booleanWitnessCoord`) satisfy
`⨅_{i ∈ ℕ} N_i = ⊥` while no **finite** subfamily does: for `j` outside a finite set `s`, the
idempotent `e_j` is a nonzero element of `⨅_{i ∈ s} N_i`.

Generic machinery: `DartLean/Slop/Framework/LocalMetaProperty.lean` (`not_MP_11_of_boolean_witness`,
`not_MP_11_of_boolean_witness_finite`, `BooleanWitness`). -/

/-- **A field is finitely cogenerated**: if `⨅ i, N i = ⊥` then some `N i = ⊥` already (otherwise
every `N i` is `⊤` and so is the infimum), and the singleton `{i}` is the finite subfamily. -/
theorem P_103_of_isField {K : Type u} [CommRing K] (hK : IsField K) : P_103.left K := by
  · intro ι N hN
    let _ : Field K := hK.toField
    by_cases hex : ∃ i, N i = ⊥
    · obtain ⟨i, hi⟩ := hex
      refine ⟨{i}, le_antisymm ?_ bot_le⟩
      calc (⨅ j ∈ ({i} : Finset ι), N j) ≤ N i :=
            iInf₂_le i (Finset.mem_singleton_self i)
        _ = ⊥ := hi
    · exfalso
      simp only [not_exists] at hex
      have htop : ∀ i, N i = ⊤ := fun i => (Ideal.eq_bot_or_top (N i)).resolve_left (hex i)
      have htop' : (⨅ i, N i) = ⊤ := by simp [htop]
      rw [htop'] at hN
      exact absurd hN (by simp)

/-- **`∏_ℕ 𝔽₂` is not finitely cogenerated.**  The coordinate annihilators
`N_i = {a | a_i = 0}` (`booleanWitnessCoord`) meet in `0`, but for `j` outside a finite set `s`
the idempotent `e_j` is a nonzero element of `⨅_{i ∈ s} N_i`. -/
theorem not_P_103_booleanWitness : ¬ P_103.left BooleanWitness.{u} := by
  · intro h
    have hbot : (⨅ i : ULift ℕ, booleanWitnessCoord i.down) = ⊥ := by
      refine le_antisymm (fun a ha => ?_) bot_le
      have hz : ∀ i : ℕ, a.down i = 0 := fun i =>
        mem_booleanWitnessCoord.mp (Submodule.mem_iInf _ |>.mp ha (ULift.up i))
      have : a = 0 := ULift.ext (funext hz)
      simp [this]
    obtain ⟨s, hs⟩ := h (ULift ℕ) (fun i => booleanWitnessCoord i.down) hbot
    set j : ℕ := (s.image ULift.down).sup id + 1 with hj
    have hmem : booleanWitnessIdem j ∈ ⨅ i ∈ s, booleanWitnessCoord i.down := by
      refine Submodule.mem_iInf _ |>.mpr fun i => Submodule.mem_iInf _ |>.mpr fun hi => ?_
      refine booleanWitnessIdem_mem_coord ?_
      have : i.down ≤ (s.image ULift.down).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem ULift.down hi)
      omega
    rw [hs] at hmem
    exact booleanWitnessIdem_ne_zero j (by simpa using hmem)

@[dart_metaproperty]
theorem not_MP_11_P_103 : ¬ MP_11 P_103 :=
  not_MP_11_of_boolean_witness BooleanWitness.boolean
    (fun hK => P_103_of_isField hK) not_P_103_booleanWitness

/-- **`MP_6` is FALSE for `P_103`**: every `𝔽₂` is finitely cogenerated but `∏_ℕ 𝔽₂` is not. -/
@[dart_metaproperty]
theorem not_MP_6_P_103 : ¬ MP_6.{u} P_103 :=
  not_MP_6_of_booleanWitness (P_103_of_isField (Field.toIsField F2Witness.{u}))
    not_P_103_booleanWitness

/-! ### Power series rings (`MP_14`) — **REFUTED** -/

open PowerSeries in
/-- **No nontrivial power series ring is finitely cogenerated.**  The `(Xⁿ)`-chain witness from
the `MP_12`/`MP_14` toolkit, in its sharpest form: the family of left ideals
`N n = R⟦X⟧ · Xⁿ` (indexed by `ULift ℕ`) has zero intersection — a series lying in every `(Xⁿ)`
has every coefficient zero — while *any* finite subfamily has intersection `(X^m) ∋ X^m ≠ 0`,
where `m` is the largest exponent occurring.

The same family also refutes `P_178` (subdirectly irreducible) in both columns; here it is the
"finitely cogenerated" clause it kills. -/
theorem not_P_103_powerSeries (R : Type u) [Ring R] [Nontrivial R] :
    ¬ P_103.left R⟦X⟧ := by
  dsimp [P_103]
  intro h
  set N : ULift.{u} ℕ → Ideal R⟦X⟧ := fun i => Ideal.span {(X : R⟦X⟧) ^ i.down} with hN
  have hbot : (⨅ i, N i) = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_iInf] at hf
    refine (Submodule.mem_bot _).2 (PowerSeries.ext fun n => ?_)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hf ⟨n + 1⟩)
    rw [← ha, smul_eq_mul, PowerSeries.coeff_mul_X_pow']
    simp
  obtain ⟨s, hs⟩ := h _ N hbot
  set m := (s.image (fun i => i.down)).sup id with hm
  have hmem : (X : R⟦X⟧) ^ m ∈ ⨅ i ∈ s, N i := by
    rw [Submodule.mem_iInf]
    intro i
    rw [Submodule.mem_iInf]
    intro hi
    have hle : i.down ≤ m := Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hi)
    refine Submodule.mem_span_singleton.mpr ⟨(X : R⟦X⟧) ^ (m - i.down), ?_⟩
    rw [smul_eq_mul, ← pow_add]
    congr 1
    omega
  rw [hs] at hmem
  have hz : (X : R⟦X⟧) ^ m = 0 := (Submodule.mem_bot _).1 hmem
  have hc := congrArg (PowerSeries.coeff m) hz
  simp [PowerSeries.coeff_X_pow] at hc

end

end DartLean
