module

public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Products.PiSpectrum
public import DartLean.Slop.Regular.VonNeumannRegular

@[expose] public section

/-! # More `MP_11` ("is a local property") engines

Complements `LocalMetaProperty.lean` (the Boolean witness `∏_ℕ 𝔽₂`, all of whose stalks are `𝔽₂`).

**Refutations:**
* `not_MP_11_of_forces_isDomain` / `not_MP_11_of_forces_isNoetherianRing` — a property holding for
  every field and forcing a domain (resp. Noetherianity) fails on `BooleanWitness`.
* `not_MP_11_of_forall_isLocalRing` — if `P` holds on **every** commutative local ring, any
  nontrivial commutative ring failing `P` refutes `MP_11 P` (all its stalks are local).  The
  standing witness is `ℤ` (`R_1`): this kills every "local ⟹ P" property that `ℤ` lacks.
* `not_MP_11_of_field_pair` — `K × K` has exactly two stalks, both `≅ K`: handles field
  properties that `𝔽₂` lacks (algebraically closed, characteristic `0`, …).
* `not_MP_11_of_boolean_witness_boolean` — the Boolean witness with the stalks remembered to be
  Boolean fields (i.e. `𝔽₂`), for "every element is a square"-type field properties.
* `not_MP_11_of_vonNeumannRegular_witness` — every stalk of a commutative von Neumann regular
  ring is a field, admitting witnesses such as DART's atomless `R_182 = lim ℚ^{2ⁿ}`.

**Positives:**
* `MP_11_of_not_isField` — vacuous for "domain, not a field" (a stalk at a minimal prime is a
  field).
* `krullDimLE_zero_of_forall_maximal` — zero-dimensionality is local (drives `MP_11` for
  Jacobson / rad-nil). -/

universe u

namespace DartLean

/-! ### Boolean-witness wrappers -/

/-- **`MP_11` fails for every property that forces a domain and holds for every field.**
Every stalk of `BooleanWitness = ∏_ℕ 𝔽₂` is a field, but `∏_ℕ 𝔽₂` is not a domain. -/
theorem not_MP_11_of_forces_isDomain {P : RingProperty}
    (hdom : ∀ {R : Type u} [Ring R], P.toPred R → IsDomain R)
    (hfield : ∀ (K : Type u) [Field K], P.left K) : ¬ MP_11.{u} P :=
  not_MP_11_of_boolean_witness (B := BooleanWitness.{u}) BooleanWitness.boolean
    (fun {K} _ hK => by
      let _ : Field K := hK.toField
      exact hfield K)
    (fun h => not_isDomain_booleanWitness (hdom h))

/-- **`MP_11` fails for every property that forces Noetherianity and holds for every field**
(every stalk of `∏_ℕ 𝔽₂` is a field; `∏_ℕ 𝔽₂` is not Noetherian). -/
theorem not_MP_11_of_forces_isNoetherianRing {P : RingProperty}
    (hnoeth : ∀ {R : Type u} [Ring R], P.toPred R → IsNoetherianRing R)
    (hfield : ∀ (K : Type u) [Field K], P.left K) : ¬ MP_11.{u} P :=
  not_MP_11_of_boolean_witness (B := BooleanWitness.{u}) BooleanWitness.boolean
    (fun {K} _ hK => by
      let _ : Field K := hK.toField
      exact hfield K)
    (fun h => not_isNoetherianRing_booleanWitness (hnoeth h))

/-! ### Local-ring, field-pair and Boolean-stalk witnesses -/

/-- **Local-ring witness.** `P` holds for every commutative local ring, `B` fails it. -/
theorem not_MP_11_of_forall_isLocalRing {P : RingProperty} {B : Type u} [CommRing B]
    [Nontrivial B] (hloc : ∀ (A : Type u) [CommRing A] [IsLocalRing A], P.left A)
    (hB : ¬ P.left B) : ¬ MP_11.{u} P :=
  fun h => hB (h fun _ _ => hloc _)

/-- A localization at a prime of a field is (isomorphic to) the field itself. -/
noncomputable def localizationAtPrimeEquivOfIsField {K : Type u} [CommRing K] (hK : IsField K)
    (p : Ideal K) [p.IsPrime] : K ≃+* Localization.AtPrime p :=
  (IsLocalization.atUnits K p.primeCompl (S := Localization.AtPrime p) (fun x hx => by
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ p.zero_mem)
    obtain ⟨y, hy⟩ := hK.mul_inv_cancel hx0
    exact IsUnit.of_mul_eq_one y hy)).toRingEquiv

/-- `K × K` is not a field. -/
theorem not_isField_pi_two {K : Type u} [CommRing K] [Nontrivial K] :
    ¬ IsField (ULift.{u} (Fin 2) → K) := by
  intro h
  have := h.isDomain
  have h0 : (Pi.single (⟨0⟩ : ULift.{u} (Fin 2)) (1 : K) : ULift.{u} (Fin 2) → K) *
      Pi.single (⟨1⟩ : ULift.{u} (Fin 2)) (1 : K) = 0 := by
    ext i; rcases i with ⟨i⟩; fin_cases i <;> simp
  rcases mul_eq_zero.mp h0 with h1 | h1
  · have := congrFun h1 (⟨0⟩ : ULift.{u} (Fin 2)); simp at this
  · have := congrFun h1 (⟨1⟩ : ULift.{u} (Fin 2)); simp at this

/-- **`K × K` witness.** A field `K` with `P`, while `K × K` lacks `P`. -/
theorem not_MP_11_of_field_pair {P : RingProperty} {K : Type u} [CommRing K] (hK : IsField K)
    (hP : P.left K) (hnot : ¬ P.left (ULift.{u} (Fin 2) → K)) : ¬ MP_11.{u} P := by
  intro h
  have : Nontrivial K := ⟨hK.exists_pair_ne⟩
  apply hnot
  refine h fun 𝔭 _ => ?_
  exact PiSpec.forall_localizationAtPrime (fun _ : ULift.{u} (Fin 2) => K)
    (Q := fun A _ => P.left A) (fun e hA => P.well_defined e hA)
    (fun _ p _ => P.well_defined (localizationAtPrimeEquivOfIsField hK p) hP) 𝔭

/-- `not_MP_11_of_field_pair` for a property that forces a field. -/
theorem not_MP_11_of_field_pair_of_isField {P : RingProperty} {K : Type u} [CommRing K]
    (hK : IsField K) (hP : P.left K)
    (hfield : ∀ {A : Type u} [CommRing A], P.left A → IsField A) : ¬ MP_11.{u} P := by
  have : Nontrivial K := ⟨hK.exists_pair_ne⟩
  exact not_MP_11_of_field_pair hK hP fun h => not_isField_pi_two (hfield h)

/-- **Boolean witness, Boolean stalks.** `P` holds for every Boolean field (i.e. `𝔽₂`). -/
theorem not_MP_11_of_boolean_witness_boolean {P : RingProperty} {B : Type u} [CommRing B]
    [Nontrivial B] (hB : ∀ a : B, a * a = a)
    (hfield : ∀ {K : Type u} [CommRing K], IsField K → (∀ a : K, a * a = a) → P.left K)
    (hnot : ¬ P.left B) : ¬ MP_11.{u} P := fun hmp =>
  hnot (hmp fun 𝔭 _ => hfield (isField_localizationAtPrime_of_boolean hB 𝔭)
    (boolean_localizationAtPrime hB 𝔭))

/-- In `BooleanWitness`, multiplying by an element that is nonzero in coordinate `m` fixes the
coordinate idempotent `e_m`. -/
theorem booleanWitness_mul_idem_of_ne_zero (x : BooleanWitness.{u}) {m : ℕ} (hm : x.down m ≠ 0) :
    x * booleanWitnessIdem m = booleanWitnessIdem m := by
  have h1 : x.down m = 1 := by
    generalize x.down m = z at hm; fin_cases z
    · exact absurd rfl hm
    · rfl
  refine ULift.ext (funext fun j => ?_)
  change x.down j * (Pi.single m 1 : ℕ → ZMod 2) j = (Pi.single m 1 : ℕ → ZMod 2) j
  rcases eq_or_ne j m with rfl | hj
  · simp [h1]
  · simp [hj]

/-! ### Von Neumann regular witnesses -/

/-- A local commutative von Neumann regular ring is a field. -/
theorem isField_of_isVonNeumannRegular_of_isLocalRing {K : Type u} [CommRing K] [IsLocalRing K]
    (h : IsVonNeumannRegular K) : IsField K := by
  refine ⟨exists_pair_ne K, mul_comm, fun {a} ha => ?_⟩
  obtain ⟨b, hb⟩ := h a
  have hi : IsIdempotentElem (b * a) := by
    change b * a * (b * a) = b * a
    calc b * a * (b * a) = b * (a * b * a) := by ring
      _ = b * a := by rw [← hb]
  rcases IsIdempotentElem.eq_zero_or_one_of_isLocalRing hi with h0 | h1
  · exact absurd (by rw [hb, mul_assoc, h0, mul_zero] : a = 0) ha
  · exact ⟨b, by rw [mul_comm]; exact h1⟩

/-- **Every stalk of a commutative von Neumann regular ring is a field.** -/
theorem isField_localizationAtPrime_of_isVonNeumannRegular {B : Type u} [CommRing B]
    (hB : IsVonNeumannRegular B) (𝔭 : Ideal B) [𝔭.IsPrime] :
    IsField (Localization.AtPrime 𝔭) := by
  refine isField_of_isVonNeumannRegular_of_isLocalRing fun z => ?_
  induction z using Localization.induction_on with
  | _ y =>
    obtain ⟨r, s⟩ := y
    obtain ⟨b, hb⟩ := hB r
    refine ⟨Localization.mk (b * s) 1, ?_⟩
    rw [Localization.mk_mul, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_mul, OneMemClass.coe_one, one_mul, mul_one]
    linear_combination ((s : B) * s) * hb

/-- **The von Neumann regular `MP_11` refutation.**  If `P` holds for every field and fails for
some nontrivial commutative von Neumann regular ring, `MP_11 P` is false. -/
theorem not_MP_11_of_vonNeumannRegular_witness {P : RingProperty} {B : Type u} [CommRing B]
    [Nontrivial B] (hB : IsVonNeumannRegular B)
    (hfield : ∀ {K : Type u} [CommRing K], IsField K → P.toPred K)
    (hnot : ¬ P.toPred B) : ¬ MP_11 P := fun hmp =>
  hnot (hmp fun 𝔭 => hfield (isField_localizationAtPrime_of_isVonNeumannRegular hB 𝔭))

/-- Von Neumann regularity transfers along ring isomorphisms (e.g. to a `ULift`). -/
theorem IsVonNeumannRegular.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (h : IsVonNeumannRegular R) : IsVonNeumannRegular S := fun x => by
  obtain ⟨y, hy⟩ := h (e.symm x)
  exact ⟨e y, by simpa using congrArg e hy⟩

/-! ### Positives -/

/-- **`MP_11` holds vacuously for a property forcing "domain, not a field".**  A nontrivial
commutative ring has a minimal prime `𝔭`, and `R_𝔭` has Krull dimension `0`
(`Ring.KrullDimLE.of_isLocalization`); a zero-dimensional domain is a field, so `R_𝔭` cannot
have the property.  Applies to DVRs (`P_160`) and complete DVRs (`P_161`). -/
theorem MP_11_of_not_isField {P : RingProperty.{u}}
    (h : ∀ {K : Type u} [CommRing K], P.left K → IsDomain K ∧ ¬ IsField K) : MP_11 P := by
  intro R _ _ H
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  obtain ⟨𝔭, h𝔭, -⟩ := Ideal.exists_minimalPrimes_le (show (⊥ : Ideal R) ≤ m from bot_le)
  have hp : 𝔭.IsPrime := h𝔭.1.1
  obtain ⟨hdom, hnf⟩ := h (@H 𝔭 hp)
  have := Ring.KrullDimLE.of_isLocalization 𝔭 h𝔭 (Localization.AtPrime 𝔭)
  exact absurd Ring.KrullDimLE.isField_of_isDomain hnf

/-! ### Zero-dimensionality is local -/

/-- **If every stalk at a maximal ideal is zero-dimensional, so is the ring.**  For a prime
`𝔭 ⊆ 𝔪` with `𝔪` maximal, `𝔭 R_𝔪` is a prime of the zero-dimensional local ring `R_𝔪`, hence
its maximal ideal; contracting gives `𝔭 = 𝔪`. -/
theorem krullDimLE_zero_of_forall_maximal {R : Type u} [CommRing R]
    (h : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], Ring.KrullDimLE 0 (Localization.AtPrime 𝔪)) :
    Ring.KrullDimLE 0 R := by
  refine .mk₀ fun p hp => ?_
  obtain ⟨m, hm, hpm⟩ := p.exists_le_maximal hp.ne_top
  have := h m
  have hdisj : Disjoint (m.primeCompl : Set R) p := by
    rw [Set.disjoint_left]
    intro x hx hxp
    exact hx (hpm hxp)
  have hQ : (p.map (algebraMap R (Localization.AtPrime m))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl _ p hp hdisj
  have hQm := Ring.KrullDimLE.eq_maximalIdeal_of_isPrime
    (p.map (algebraMap R (Localization.AtPrime m)))
  have hcomap := IsLocalization.under_map_of_isPrime_disjoint m.primeCompl
    (Localization.AtPrime m) hp hdisj
  rw [hQm] at hcomap
  have hmm : (IsLocalRing.maximalIdeal (Localization.AtPrime m)).comap
      (algebraMap R (Localization.AtPrime m)) = m :=
    IsLocalization.AtPrime.under_maximalIdeal _ m
  exact (hcomap.symm.trans hmm) ▸ hm

/-- **A local ring whose Jacobson radical is nil is zero-dimensional**: the maximal ideal is the
Jacobson radical, hence the nilradical, which lies in every prime. -/
theorem krullDimLE_zero_of_isLocalRing_of_jacobson_nil {L : Type u} [CommRing L] [IsLocalRing L]
    (h : ∀ x ∈ (⊥ : Ideal L).jacobson, IsNilpotent x) : Ring.KrullDimLE 0 L := by
  have hnil : nilradical L = IsLocalRing.maximalIdeal L := by
    refine le_antisymm (nilradical_le_prime _) fun x hx => ?_
    rw [← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hx
    exact h x hx
  have : (nilradical L).IsMaximal := hnil ▸ IsLocalRing.maximalIdeal.isMaximal L
  exact Ring.KrullDimLE.of_isMaximal_nilradical L

end DartLean
